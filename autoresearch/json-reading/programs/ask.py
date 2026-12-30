import socket,sys,re
b=open(sys.argv[2],"rb").read(); s=socket.create_connection(("127.0.0.1",3000))
for _ in range(int(sys.argv[1])):
    s.sendall(b"POST /deserialization HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n"%len(b)+b); g=b""
    while b"\r\n\r\n" not in g: g+=s.recv(1<<20)
print(g[9:12].decode())
