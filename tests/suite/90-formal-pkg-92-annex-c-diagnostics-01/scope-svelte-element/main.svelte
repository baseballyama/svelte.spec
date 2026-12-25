<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} scope="row">x</svelte:element>
<svelte:element this={tag} scope>x</svelte:element>
<svelte:element this={tag} scope="">x</svelte:element>
<svelte:element this={tag} scope={x}>x</svelte:element>
<svelte:element this={tag} SCOPE="col">x</svelte:element>
<svelte:element this={tag} scoped>x</svelte:element>
<svelte:element this={tag} scope="col" {...rest}>x</svelte:element>
