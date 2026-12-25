<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<H1 scope="col"></H1>
<svelte:element this={tag} scope="col"></svelte:element>
<th scope="col"></th>
