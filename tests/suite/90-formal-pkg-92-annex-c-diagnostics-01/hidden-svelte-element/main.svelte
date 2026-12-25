<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-hidden="true">x</svelte:element>
<svelte:element this={tag} aria-hidden="false">x</svelte:element>
<svelte:element this={tag} aria-hidden>x</svelte:element>
<svelte:element this={tag} aria-hidden="">x</svelte:element>
<svelte:element this={tag} aria-hidden={x}>x</svelte:element>
<svelte:element this={tag} aria-hidden="a{x}">x</svelte:element>
<svelte:element this={tag} ARIA-HIDDEN="true">x</svelte:element>
<svelte:element this={tag} aria-hide={x}>x</svelte:element>
<svelte:element this={tag} hidden>x</svelte:element>
