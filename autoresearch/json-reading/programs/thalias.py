import os,re,shutil,subprocess as sp
J=os.path.expanduser("~/.cache/json-reading/"); L=J+"lab/"
def make(name, rev, schema, ez):
    d=L+name; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    sp.run(f"git -C {J}thalia archive {rev} | tar -x -C {d}",shell=True,check=True)
    for root,_,fs in os.walk(d):
        for f in fs:
            if not f.endswith(".bend"): continue
            p=os.path.join(root,f); s=open(p).read(); rel=lambda t: os.path.relpath(t,root)
            if schema: s=re.sub(r"import 0xedda8ad76d1b79eddcccc14afc591055/",f"import ./{rel(d+'/libs/ezschema')}/",s)
            if ez:
                s=s.replace("import ezjson@1.8.0.0/",f"import ./{rel(J+'ezjson')}/").replace("import ezhttp@0.36.0.0/",f"import ./{rel(J+'ezhttp')}/")
            open(p,"w").write(s.replace("import ./../","import ../"))
    e=dict(os.environ,BEND_NO_TELEMETRY="1",CC="/nix/store/75hi697yixxj564sh91h4cx5vmy1iqy2-clang-wrapper-19.1.7/bin/clang",BEND_LIB=os.path.expanduser("~/.cache/web-bench/thalia/.ez/lib"))
    o=sp.run(["bend","main.bend","-o",L+name+".bin"],cwd=d+"/bench",capture_output=True,text=True,env=e); print(name,(o.stdout+o.stderr)[-400:])
make("th_base","origin/main",False,False); make("th_schema","HEAD",True,False); make("th_all","HEAD",True,True)
