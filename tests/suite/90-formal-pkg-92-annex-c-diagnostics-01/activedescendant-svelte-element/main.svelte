<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-activedescendant="a">x</svelte:element>
<svelte:element this={tag} aria-activedescendant={x}>x</svelte:element>
<svelte:element this={tag} ARIA-ACTIVEDESCENDANT="a">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" tabindex="0">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" tabindex={x}>x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" TABINDEX="0">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" {...rest}>x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" onclick={f} onkeydown={f}>x</svelte:element>
