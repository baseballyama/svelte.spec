<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="button" onclick={f} {...rest}>x</div>
<svelte:element this={tag} role="button" onclick={f} {...rest}>x</svelte:element>
<div role="button" onclick={f} disabled>x</div>
<svelte:element this={tag} role="button" onclick={f} disabled>x</svelte:element>
<div role="button" onclick={f} disabled="false">x</div>
<svelte:element this={tag} role="button" onclick={f} disabled="false">x</svelte:element>
<div role="button" onclick={f} aria-disabled="true">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-disabled="true">x</svelte:element>
<div role="button" onclick={f} aria-hidden="true">x</div>
<svelte:element this={tag} role="button" onclick={f} aria-hidden="true">x</svelte:element>
<div role="button" onclick={f} aria-hidden>x</div>
<svelte:element this={tag} role="button" onclick={f} aria-hidden>x</svelte:element>
<div role="button" onclick={f} aria-hidden={x}>x</div>
<svelte:element this={tag} role="button" onclick={f} aria-hidden={x}>x</svelte:element>
<div role="button" onclick={f} tabindex="0">x</div>
<svelte:element this={tag} role="button" onclick={f} tabindex="0">x</svelte:element>
<div role="button" onclick={f} tabindex={x}>x</div>
<svelte:element this={tag} role="button" onclick={f} tabindex={x}>x</svelte:element>
<div role="button" onclick={f} tabindex>x</div>
<svelte:element this={tag} role="button" onclick={f} tabindex>x</svelte:element>
<div role="button" onclick={f} tabindex="-1">x</div>
<svelte:element this={tag} role="button" onclick={f} tabindex="-1">x</svelte:element>
