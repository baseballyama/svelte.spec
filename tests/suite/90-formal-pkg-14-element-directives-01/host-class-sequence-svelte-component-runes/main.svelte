<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

<svelte:component this={Child} class:act={a, b} />
