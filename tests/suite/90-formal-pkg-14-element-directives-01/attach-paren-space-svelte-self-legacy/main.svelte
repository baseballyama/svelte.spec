<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

{#if c}<svelte:self {@attach  ( act, act ) } />{/if}
