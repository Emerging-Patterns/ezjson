import socket,sys
s=socket.create_connection(("127.0.0.1",3000))
for _ in range(int(sys.argv[1])):
    s.sendall(b"GET /user/12345678 HTTP/1.1\r\nHost: 127.0.0.1:3000\r\n\r\n"); g=b""
    while b"\r\n\r\n" not in g: g+=s.recv(1<<20)
print(g[9:12].decode())
