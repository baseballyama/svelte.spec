<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} access-key="k">x</svelte:element>
<svelte:element this={tag} data-accesskey="k">x</svelte:element>
