<script　  >
	let n = $state(1);
	let tag = 'b';
	const up = () => n++;
	const act = () => {};
</script　  >
<button　  onclick　  =　  {up}　  >+</button　  ><p　  style:color　  =　  "red"　  use:act　  class:big　  =　  {n > 1}　  >{n}</p　  >{#await　  n　  }wait{:then　  v　  }<i>{v}</i>{:catch　  e　  }{e}{　  /await　  }<svelte:element　  this　  =　  {tag}　  title　  =　  't'　  >x</svelte:element　  >
