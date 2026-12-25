<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} accesskey="k">x</svelte:element>
<svelte:element this={tag} accesskey>x</svelte:element>
<svelte:element this={tag} accesskey="">x</svelte:element>
<svelte:element this={tag} accesskey={x}>x</svelte:element>
<svelte:element this={tag} AccessKey="k">x</svelte:element>
<svelte:element this={tag} accesskey="k" {...rest}>x</svelte:element>
