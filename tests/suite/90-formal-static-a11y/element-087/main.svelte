<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<svelte:element this={tag}>x</svelte:element>
<svelte:element this={tag} onclick={f}>x</svelte:element>
<svelte:element this={tag} onmousedown={f} onkeydown={f}>x</svelte:element>
<svelte:element this={tag} tabindex="0">x</svelte:element>
<svelte:element this={tag} tabindex="-1" onclick={f}>x</svelte:element>
<svelte:element this={tag} tabindex>x</svelte:element>
<svelte:element this={tag} aria-checked="true">x</svelte:element>
<svelte:element this={tag} aria-label="l" aria-sort="none">x</svelte:element>
<svelte:element this={tag} role="presentation" onclick={f}>x</svelte:element>
<svelte:element this={tag} role="button" onclick={f}>x</svelte:element>
<svelte:element this={tag} role="listbox">x</svelte:element>
<svelte:element this={tag} role="gridcell">x</svelte:element>
<svelte:element this={tag} autofocus>x</svelte:element>
<svelte:element this={tag} scope="col">x</svelte:element>
<svelte:element this={tag} accesskey="k">x</svelte:element>
<svelte:element this={tag} alt="a" title="t">x</svelte:element>
<svelte:element this={tag} href="/">x</svelte:element>
<svelte:element this={tag} {...x}>x</svelte:element>
