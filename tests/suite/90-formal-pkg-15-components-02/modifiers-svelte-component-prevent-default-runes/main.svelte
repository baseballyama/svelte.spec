<script>
	import Child from './Child.svelte';
	let { a, b, c, v, r, rest } = {};
	function f() {
		return act;
	}
	function act() {}
	function trans() {
		return {};
	}
</script>

<svelte:component this={Child} on:click|preventDefault={f} />
