<script　  >
	let n = $state(0);
	let id = 'i';
	const up = () => n++;
</script　  >
<button　  onclick　  =　  {up}　  >{　  n　  }</button　  ><p　  {　  id　  }　  title　  =　  "t{　  n　  }"　  lang　  =　  en　  class:on　  =　  {n > 0}　  data-x　  =　  {"v"}　  >a<br　  />b<input　  disabled　  value　  =　  'v'　  ></p　  >
