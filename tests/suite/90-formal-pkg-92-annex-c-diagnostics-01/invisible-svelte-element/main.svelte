<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-busy="true">x</svelte:element>
<svelte:element this={tag} ARIA-Busy="true" aria-atomic="false">x</svelte:element>
<svelte:element this={tag} aria-busy={x}>x</svelte:element>
<svelte:element this={tag} aria-nope="a">x</svelte:element>
<svelte:element this={tag} aria="a" ariabusy="b">x</svelte:element>
<svelte:element this={tag} role={x}>x</svelte:element>
<svelte:element this={tag} ROLE="none">x</svelte:element>
<svelte:element this={tag} role>x</svelte:element>
