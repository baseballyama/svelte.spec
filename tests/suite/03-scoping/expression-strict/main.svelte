<p>{(function () { return this; })() === undefined}</p>
<p>{(() => { try { undeclaredStrictTarget = 1; return 'sloppy'; } catch (e) { return e.name; } })()}</p>
