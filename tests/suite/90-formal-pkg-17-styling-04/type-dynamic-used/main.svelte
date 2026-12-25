<script>
	const tags = { p: 'p' };
</script>

<svelte:element this={tags.p} id="i">x</svelte:element>

<style>
	q { color: red; }
	p { color: red; }
	* { color: red; }
	q#i { color: red; }
</style>
