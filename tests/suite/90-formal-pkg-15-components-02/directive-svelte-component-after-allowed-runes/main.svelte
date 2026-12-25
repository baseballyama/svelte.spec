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

<svelte:component this={Child} title="t" {...rest} bind:value={v} on:click={f} {@attach act} use:act />
