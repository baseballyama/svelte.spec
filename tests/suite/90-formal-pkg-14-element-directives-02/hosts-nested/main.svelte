<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<div use:act use:act="{x}" use:act|m = { x } {@attach att} { @attach
	(x, att) } class:x class:a = "{ x }" style:color|important="{x}" style:width={x}>a{#if x}<svelte:element this={'p'} use:act use:act="{x}" use:act|m = { x } {@attach att} { @attach
	(x, att) } class:x class:a = "{ x }" style:color|important="{x}" style:width={x}>{#each [1] as n}<Child {@attach att}>{n}<i use:act use:act="{x}" use:act|m = { x } {@attach att} { @attach
	(x, att) } class:x class:a = "{ x }" style:color|important="{x}" style:width={x}>b</i></Child>{/each}</svelte:element>{/if}</div>
