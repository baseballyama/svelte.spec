<script>
	let { tag = 'details' } = $props();
</script>

<svelte:element this={tag}>a</svelte:element>

<style>
	[open] { color: red; }
</style>
