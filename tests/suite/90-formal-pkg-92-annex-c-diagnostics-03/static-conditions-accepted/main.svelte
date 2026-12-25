<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<li ondrop={f}>x</li>
<button ondrop={f}>x</button>
<div ondrop={f} {...rest}>x</div>
<li ondrop={f} {...rest}>x</li>
<button ondrop={f} {...rest}>x</button>
<svelte:element this={tag} ondrop={f} {...rest}>x</svelte:element>
<div ondrop={f} aria-hidden="true">x</div>
<li ondrop={f} aria-hidden="true">x</li>
<button ondrop={f} aria-hidden="true">x</button>
<svelte:element this={tag} ondrop={f} aria-hidden="true">x</svelte:element>
<div ondrop={f} aria-hidden>x</div>
<li ondrop={f} aria-hidden>x</li>
<button ondrop={f} aria-hidden>x</button>
<svelte:element this={tag} ondrop={f} aria-hidden>x</svelte:element>
<div ondrop={f} aria-hidden={x}>x</div>
<li ondrop={f} aria-hidden={x}>x</li>
<button ondrop={f} aria-hidden={x}>x</button>
<svelte:element this={tag} ondrop={f} aria-hidden={x}>x</svelte:element>
<div ondrop={f} aria-hidden="{x}">x</div>
<li ondrop={f} aria-hidden="{x}">x</li>
<button ondrop={f} aria-hidden="{x}">x</button>
<svelte:element this={tag} ondrop={f} aria-hidden="{x}">x</svelte:element>
<li ondrop={f} aria-hidden="false">x</li>
<button ondrop={f} aria-hidden="false">x</button>
<li ondrop={f} aria-hidden="">x</li>
<button ondrop={f} aria-hidden="">x</button>
<li ondrop={f} hidden>x</li>
<button ondrop={f} hidden>x</button>
<li ondrop={f} disabled>x</li>
<button ondrop={f} disabled>x</button>
<li ondrop={f} aria-disabled="true">x</li>
<button ondrop={f} aria-disabled="true">x</button>
<li ondrop={f} contenteditable>x</li>
<button ondrop={f} contenteditable>x</button>
<li ondrop={f} contenteditable="false">x</li>
<button ondrop={f} contenteditable="false">x</button>
<li ondrop={f} contenteditable={x}>x</li>
<button ondrop={f} contenteditable={x}>x</button>
<div ondrop={f} role>x</div>
<li ondrop={f} role>x</li>
<button ondrop={f} role>x</button>
<svelte:element this={tag} ondrop={f} role>x</svelte:element>
<div ondrop={f} role={x}>x</div>
<li ondrop={f} role={x}>x</li>
<button ondrop={f} role={x}>x</button>
<svelte:element this={tag} ondrop={f} role={x}>x</svelte:element>
<li ondrop={f} role="">x</li>
<button ondrop={f} role="">x</button>
<div ondrop={f} role="{x}">x</div>
<li ondrop={f} role="{x}">x</li>
<button ondrop={f} role="{x}">x</button>
<svelte:element this={tag} ondrop={f} role="{x}">x</svelte:element>
<div ondrop={f} role="link {x}">x</div>
<li ondrop={f} role="link {x}">x</li>
<button ondrop={f} role="link {x}">x</button>
<svelte:element this={tag} ondrop={f} role="link {x}">x</svelte:element>
<li ondrop={f} role="Bogus">x</li>
<button ondrop={f} role="Bogus">x</button>
<div ondrop={f} role="none">x</div>
<li ondrop={f} role="none">x</li>
<button ondrop={f} role="none">x</button>
<svelte:element this={tag} ondrop={f} role="none">x</svelte:element>
<div ondrop={f} role="bogus none">x</div>
<li ondrop={f} role="bogus none">x</li>
<button ondrop={f} role="bogus none">x</button>
<svelte:element this={tag} ondrop={f} role="bogus none">x</svelte:element>
<div ondrop={f} role="link">x</div>
<li ondrop={f} role="link">x</li>
<button ondrop={f} role="link">x</button>
<svelte:element this={tag} ondrop={f} role="link">x</svelte:element>
<div ondrop={f} role="article">x</div>
<li ondrop={f} role="article">x</li>
<button ondrop={f} role="article">x</button>
<svelte:element this={tag} ondrop={f} role="article">x</svelte:element>
<li ondrop={f} role="generic">x</li>
<button ondrop={f} role="generic">x</button>
<div ondrop={f} role="window">x</div>
<li ondrop={f} role="window">x</li>
<button ondrop={f} role="window">x</button>
<svelte:element this={tag} ondrop={f} role="window">x</svelte:element>
<li ondrop={f} tabindex="0">x</li>
<button ondrop={f} tabindex="0">x</button>
<li ondrop={f} {@attach f}>x</li>
<button ondrop={f} {@attach f}>x</button>
