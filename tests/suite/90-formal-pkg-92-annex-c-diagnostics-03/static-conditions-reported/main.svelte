<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div ondrop={f}>x</div>
<svelte:element this={tag} ondrop={f}>x</svelte:element>
<div ondrop={f} aria-hidden="false">x</div>
<svelte:element this={tag} ondrop={f} aria-hidden="false">x</svelte:element>
<div ondrop={f} aria-hidden="">x</div>
<svelte:element this={tag} ondrop={f} aria-hidden="">x</svelte:element>
<div ondrop={f} hidden>x</div>
<svelte:element this={tag} ondrop={f} hidden>x</svelte:element>
<div ondrop={f} disabled>x</div>
<svelte:element this={tag} ondrop={f} disabled>x</svelte:element>
<div ondrop={f} aria-disabled="true">x</div>
<svelte:element this={tag} ondrop={f} aria-disabled="true">x</svelte:element>
<div ondrop={f} contenteditable>x</div>
<svelte:element this={tag} ondrop={f} contenteditable>x</svelte:element>
<div ondrop={f} contenteditable="false">x</div>
<svelte:element this={tag} ondrop={f} contenteditable="false">x</svelte:element>
<div ondrop={f} contenteditable={x}>x</div>
<svelte:element this={tag} ondrop={f} contenteditable={x}>x</svelte:element>
<div ondrop={f} role="">x</div>
<svelte:element this={tag} ondrop={f} role="">x</svelte:element>
<div ondrop={f} role="Bogus">x</div>
<svelte:element this={tag} ondrop={f} role="Bogus">x</svelte:element>
<div ondrop={f} role="generic">x</div>
<svelte:element this={tag} ondrop={f} role="generic">x</svelte:element>
<div ondrop={f} tabindex="0">x</div>
<svelte:element this={tag} ondrop={f} tabindex="0">x</svelte:element>
<div ondrop={f} {@attach f}>x</div>
<svelte:element this={tag} ondrop={f} {@attach f}>x</svelte:element>
