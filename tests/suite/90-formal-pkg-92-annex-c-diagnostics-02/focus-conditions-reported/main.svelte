<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="button" onclick={f}>x</div>
<svelte:element this={tag} role="button" onclick={f}>x</svelte:element>
<div role="button" onclick={f} disabled="">x</div>
<svelte:element this={tag} role="button" onclick={f} disabled="">x</svelte:element>
<div role="button" onclick={f} disabled={x}>x</div>
<svelte:element this={tag} role="button" onclick={f} disabled={x}>x</svelte:element>
<div role="button" onclick={f} disabled="{x}">x</div>
<svelte:element this={tag} role="button" onclick={f} disabled="{x}">x</svelte:element>
<div role="button" onclick={f} DISABLED>x</div>
<svelte:element this={tag} role="button" onclick={f} DISABLED>x</svelte:element>
<div role="button" onclick={f} aria-disabled="TRUE">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-disabled="TRUE">x</svelte:element>
<div role="button" onclick={f} aria-disabled>x</div>
<svelte:element this={tag} role="button" onclick={f} aria-disabled>x</svelte:element>
<div role="button" onclick={f} aria-disabled={x}>x</div>
<svelte:element this={tag} role="button" onclick={f} aria-disabled={x}>x</svelte:element>
<div role="button" onclick={f} aria-disabled="false">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-disabled="false">x</svelte:element>
<div role="button" onclick={f} aria-hidden="false">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-hidden="false">x</svelte:element>
<div role="button" onclick={f} aria-hidden="">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-hidden="">x</svelte:element>
<div role="button" onclick={f} ARIA-HIDDEN="true">x</div>
<svelte:element this={tag} role="button" onclick={f} ARIA-HIDDEN="true">x</svelte:element>
<div role="button" onclick={f} TABINDEX="0">x</div>
<svelte:element this={tag} role="button" onclick={f} TABINDEX="0">x</svelte:element>
<div role="button" onclick={f} contenteditable>x</div>
<svelte:element this={tag} role="button" onclick={f} contenteditable>x</svelte:element>
<div role="button" onclick={f} hidden>x</div>
<svelte:element this={tag} role="button" onclick={f} hidden>x</svelte:element>
