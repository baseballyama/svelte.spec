<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<svelte:document use:act use:act="{x}" use:act|m = { x } {@attach att} { @attach
	(x, att) }/>
