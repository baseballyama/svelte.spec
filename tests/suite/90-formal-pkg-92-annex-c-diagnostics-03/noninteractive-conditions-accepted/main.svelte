<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onmousedown={f}>x</div>
<button onmousedown={f}>x</button>
<svelte:element this={tag} onmousedown={f}>x</svelte:element>
<div onmousedown={f} {...rest}>x</div>
<li onmousedown={f} {...rest}>x</li>
<button onmousedown={f} {...rest}>x</button>
<svelte:element this={tag} onmousedown={f} {...rest}>x</svelte:element>
<div onmousedown={f} aria-hidden="true">x</div>
<li onmousedown={f} aria-hidden="true">x</li>
<button onmousedown={f} aria-hidden="true">x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden="true">x</svelte:element>
<div onmousedown={f} aria-hidden>x</div>
<li onmousedown={f} aria-hidden>x</li>
<button onmousedown={f} aria-hidden>x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden>x</svelte:element>
<div onmousedown={f} aria-hidden={x}>x</div>
<li onmousedown={f} aria-hidden={x}>x</li>
<button onmousedown={f} aria-hidden={x}>x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden={x}>x</svelte:element>
<div onmousedown={f} aria-hidden="{x}">x</div>
<li onmousedown={f} aria-hidden="{x}">x</li>
<button onmousedown={f} aria-hidden="{x}">x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden="{x}">x</svelte:element>
<div onmousedown={f} aria-hidden="false">x</div>
<button onmousedown={f} aria-hidden="false">x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden="false">x</svelte:element>
<div onmousedown={f} aria-hidden="">x</div>
<button onmousedown={f} aria-hidden="">x</button>
<svelte:element this={tag} onmousedown={f} aria-hidden="">x</svelte:element>
<div onmousedown={f} hidden>x</div>
<button onmousedown={f} hidden>x</button>
<svelte:element this={tag} onmousedown={f} hidden>x</svelte:element>
<div onmousedown={f} disabled>x</div>
<button onmousedown={f} disabled>x</button>
<svelte:element this={tag} onmousedown={f} disabled>x</svelte:element>
<div onmousedown={f} aria-disabled="true">x</div>
<button onmousedown={f} aria-disabled="true">x</button>
<svelte:element this={tag} onmousedown={f} aria-disabled="true">x</svelte:element>
<div onmousedown={f} contenteditable>x</div>
<li onmousedown={f} contenteditable>x</li>
<button onmousedown={f} contenteditable>x</button>
<svelte:element this={tag} onmousedown={f} contenteditable>x</svelte:element>
<div onmousedown={f} contenteditable="false">x</div>
<li onmousedown={f} contenteditable="false">x</li>
<button onmousedown={f} contenteditable="false">x</button>
<svelte:element this={tag} onmousedown={f} contenteditable="false">x</svelte:element>
<div onmousedown={f} contenteditable={x}>x</div>
<li onmousedown={f} contenteditable={x}>x</li>
<button onmousedown={f} contenteditable={x}>x</button>
<svelte:element this={tag} onmousedown={f} contenteditable={x}>x</svelte:element>
<div onmousedown={f} role>x</div>
<li onmousedown={f} role>x</li>
<button onmousedown={f} role>x</button>
<svelte:element this={tag} onmousedown={f} role>x</svelte:element>
<div onmousedown={f} role={x}>x</div>
<li onmousedown={f} role={x}>x</li>
<button onmousedown={f} role={x}>x</button>
<svelte:element this={tag} onmousedown={f} role={x}>x</svelte:element>
<div onmousedown={f} role="">x</div>
<li onmousedown={f} role="">x</li>
<button onmousedown={f} role="">x</button>
<svelte:element this={tag} onmousedown={f} role="">x</svelte:element>
<div onmousedown={f} role="{x}">x</div>
<li onmousedown={f} role="{x}">x</li>
<button onmousedown={f} role="{x}">x</button>
<svelte:element this={tag} onmousedown={f} role="{x}">x</svelte:element>
<div onmousedown={f} role="link {x}">x</div>
<li onmousedown={f} role="link {x}">x</li>
<button onmousedown={f} role="link {x}">x</button>
<svelte:element this={tag} onmousedown={f} role="link {x}">x</svelte:element>
<div onmousedown={f} role="Bogus">x</div>
<li onmousedown={f} role="Bogus">x</li>
<button onmousedown={f} role="Bogus">x</button>
<svelte:element this={tag} onmousedown={f} role="Bogus">x</svelte:element>
<div onmousedown={f} role="none">x</div>
<li onmousedown={f} role="none">x</li>
<button onmousedown={f} role="none">x</button>
<svelte:element this={tag} onmousedown={f} role="none">x</svelte:element>
<div onmousedown={f} role="bogus none">x</div>
<li onmousedown={f} role="bogus none">x</li>
<button onmousedown={f} role="bogus none">x</button>
<svelte:element this={tag} onmousedown={f} role="bogus none">x</svelte:element>
<div onmousedown={f} role="link">x</div>
<li onmousedown={f} role="link">x</li>
<button onmousedown={f} role="link">x</button>
<svelte:element this={tag} onmousedown={f} role="link">x</svelte:element>
<button onmousedown={f} role="article">x</button>
<div onmousedown={f} role="generic">x</div>
<li onmousedown={f} role="generic">x</li>
<button onmousedown={f} role="generic">x</button>
<svelte:element this={tag} onmousedown={f} role="generic">x</svelte:element>
<div onmousedown={f} role="window">x</div>
<li onmousedown={f} role="window">x</li>
<button onmousedown={f} role="window">x</button>
<svelte:element this={tag} onmousedown={f} role="window">x</svelte:element>
<div onmousedown={f} tabindex="0">x</div>
<button onmousedown={f} tabindex="0">x</button>
<svelte:element this={tag} onmousedown={f} tabindex="0">x</svelte:element>
<div onmousedown={f} {@attach f}>x</div>
<button onmousedown={f} {@attach f}>x</button>
<svelte:element this={tag} onmousedown={f} {@attach f}>x</svelte:element>
