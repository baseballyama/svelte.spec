<script>
	let n = 0;
	let xs = ['a'];
	const up = () => n++;
</script>
<button onclick　  =　  {up}　  >+</button>{　  #if　  n > 0　  }<b>{n}</b>{　  :else　  if　  n < 0　  }neg{　  :else　  }<i>zero</i>{　  /if　  }{#each　  xs as　  x　  }{　  @const　  y　  =　  x + n　  }<s>{y}</s>{　  /each　  }{　  #key　  n　  }<em>k</em>{　  /key　  }{　  @html　  'h'　  }
