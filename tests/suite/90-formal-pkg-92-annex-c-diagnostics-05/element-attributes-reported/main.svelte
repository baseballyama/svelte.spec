<script>
	let { x, tag, C, f } = $props();
</script>

<svelte:element this={tag} accesskey="a"></svelte:element>
<svelte:element this={tag} autofocus></svelte:element>
<svelte:element this={tag} tabindex="1"></svelte:element>
<svelte:element this={tag} aria-foo="a"></svelte:element>
<svelte:element this={tag} aria-hidden="yes"></svelte:element>
<svelte:element this={tag} aria-level="a"></svelte:element>
<svelte:element this={tag} aria-pressed="a"></svelte:element>
<svelte:element this={tag} role="foo"></svelte:element>
<svelte:element this={tag} role="range"></svelte:element>
<svelte:element this={tag} role="alert" aria-checked="true"></svelte:element>
<svelte:element this={tag} onclick={f}></svelte:element>
<svelte:element this={tag} role="button" onclick={f}></svelte:element>
<svelte:element this={tag} role="article" onclick={f}></svelte:element>
<svelte:element this={tag} onmouseover={f}></svelte:element>
<svelte:element this={tag} onmouseout={f}></svelte:element>
<svelte:element this={tag} onmousedown={f}></svelte:element>
<svg><svelte:element this={"image"} accesskey="a"></svelte:element></svg>
