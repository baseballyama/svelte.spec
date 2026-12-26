<script>
	let { x, tag, C, f } = $props();
</script>

<svelte:element this={tag} tabindex="0"></svelte:element>
<svelte:element this={tag} role="none none"></svelte:element>
<svelte:element this={tag} role="heading"></svelte:element>
<svelte:element this={tag} role="listitem" aria-level="1"></svelte:element>
<svelte:element this={tag} aria-activedescendant="a"></svelte:element>
<svelte:element this={tag} scope="row"></svelte:element>
<svelte:element this={tag} role="checkbox"></svelte:element>
<svelte:element this={tag} contenteditable="true" tabindex="0"></svelte:element>
<svelte:element this={tag} role="button" tabindex="0" onclick={f} onkeydown={f}></svelte:element>
<svelte:element this={"div"} aria-activedescendant="a" scope="row" tabindex="0"></svelte:element>
