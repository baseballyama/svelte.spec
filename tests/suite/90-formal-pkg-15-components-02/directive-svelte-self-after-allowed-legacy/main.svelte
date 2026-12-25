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

{#if c}<svelte:self title="t" {...rest} bind:value={v} on:click={f} {@attach act} use:act />{/if}
