<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<svelte:element this={tag} role="" />
<svelte:element this={tag} role=" " />
