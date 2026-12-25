<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<button tabindex="0">x</button>
<svelte:element this={tag} tabindex="0">x</svelte:element>
<button tabindex="0" {...rest}>x</button>
<svelte:element this={tag} tabindex="0" {...rest}>x</svelte:element>
<button tabindex="0" aria-hidden="true">x</button>
<svelte:element this={tag} tabindex="0" aria-hidden="true">x</svelte:element>
<button tabindex="0" aria-hidden>x</button>
<svelte:element this={tag} tabindex="0" aria-hidden>x</svelte:element>
<button tabindex="0" aria-hidden={x}>x</button>
<svelte:element this={tag} tabindex="0" aria-hidden={x}>x</svelte:element>
<button tabindex="0" aria-hidden="{x}">x</button>
<svelte:element this={tag} tabindex="0" aria-hidden="{x}">x</svelte:element>
<button tabindex="0" aria-hidden="false">x</button>
<svelte:element this={tag} tabindex="0" aria-hidden="false">x</svelte:element>
<button tabindex="0" aria-hidden="">x</button>
<svelte:element this={tag} tabindex="0" aria-hidden="">x</svelte:element>
<button tabindex="0" hidden>x</button>
<svelte:element this={tag} tabindex="0" hidden>x</svelte:element>
<button tabindex="0" disabled>x</button>
<svelte:element this={tag} tabindex="0" disabled>x</svelte:element>
<button tabindex="0" aria-disabled="true">x</button>
<svelte:element this={tag} tabindex="0" aria-disabled="true">x</svelte:element>
<button tabindex="0" contenteditable>x</button>
<svelte:element this={tag} tabindex="0" contenteditable>x</svelte:element>
<button tabindex="0" contenteditable="false">x</button>
<svelte:element this={tag} tabindex="0" contenteditable="false">x</svelte:element>
<button tabindex="0" contenteditable={x}>x</button>
<svelte:element this={tag} tabindex="0" contenteditable={x}>x</svelte:element>
<button tabindex="0" role>x</button>
<svelte:element this={tag} tabindex="0" role>x</svelte:element>
<button tabindex="0" role={x}>x</button>
<svelte:element this={tag} tabindex="0" role={x}>x</svelte:element>
<button tabindex="0" role="">x</button>
<svelte:element this={tag} tabindex="0" role="">x</svelte:element>
<button tabindex="0" role="{x}">x</button>
<svelte:element this={tag} tabindex="0" role="{x}">x</svelte:element>
<button tabindex="0" role="link {x}">x</button>
<svelte:element this={tag} tabindex="0" role="link {x}">x</svelte:element>
<button tabindex="0" role="Bogus">x</button>
<svelte:element this={tag} tabindex="0" role="Bogus">x</svelte:element>
<button tabindex="0" role="none">x</button>
<svelte:element this={tag} tabindex="0" role="none">x</svelte:element>
<button tabindex="0" role="bogus none">x</button>
<svelte:element this={tag} tabindex="0" role="bogus none">x</svelte:element>
<div tabindex="0" role="link">x</div>
<li tabindex="0" role="link">x</li>
<button tabindex="0" role="link">x</button>
<svelte:element this={tag} tabindex="0" role="link">x</svelte:element>
<button tabindex="0" role="article">x</button>
<svelte:element this={tag} tabindex="0" role="article">x</svelte:element>
<button tabindex="0" role="generic">x</button>
<svelte:element this={tag} tabindex="0" role="generic">x</svelte:element>
<button tabindex="0" role="window">x</button>
<svelte:element this={tag} tabindex="0" role="window">x</svelte:element>
<button tabindex="0" {@attach f}>x</button>
<svelte:element this={tag} tabindex="0" {@attach f}>x</svelte:element>
