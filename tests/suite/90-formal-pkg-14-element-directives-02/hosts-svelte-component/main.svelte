<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<svelte:component this={Child} {@attach att}/>
<svelte:component this={Child} { @attach
	((x, att)) }/>
