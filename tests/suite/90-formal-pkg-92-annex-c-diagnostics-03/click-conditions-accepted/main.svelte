<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<button onclick={f}>x</button>
<svelte:element this={tag} onclick={f}>x</svelte:element>
<div onclick={f} {...rest}>x</div>
<p onclick={f} {...rest}>x</p>
<button onclick={f} {...rest}>x</button>
<svelte:element this={tag} onclick={f} {...rest}>x</svelte:element>
<div onclick={f} aria-hidden="true">x</div>
<p onclick={f} aria-hidden="true">x</p>
<button onclick={f} aria-hidden="true">x</button>
<svelte:element this={tag} onclick={f} aria-hidden="true">x</svelte:element>
<div onclick={f} aria-hidden>x</div>
<p onclick={f} aria-hidden>x</p>
<button onclick={f} aria-hidden>x</button>
<svelte:element this={tag} onclick={f} aria-hidden>x</svelte:element>
<div onclick={f} aria-hidden={x}>x</div>
<p onclick={f} aria-hidden={x}>x</p>
<button onclick={f} aria-hidden={x}>x</button>
<svelte:element this={tag} onclick={f} aria-hidden={x}>x</svelte:element>
<div onclick={f} aria-hidden="{x}">x</div>
<p onclick={f} aria-hidden="{x}">x</p>
<button onclick={f} aria-hidden="{x}">x</button>
<svelte:element this={tag} onclick={f} aria-hidden="{x}">x</svelte:element>
<button onclick={f} aria-hidden="false">x</button>
<svelte:element this={tag} onclick={f} aria-hidden="false">x</svelte:element>
<button onclick={f} aria-hidden="">x</button>
<svelte:element this={tag} onclick={f} aria-hidden="">x</svelte:element>
<button onclick={f} hidden>x</button>
<svelte:element this={tag} onclick={f} hidden>x</svelte:element>
<button onclick={f} disabled>x</button>
<svelte:element this={tag} onclick={f} disabled>x</svelte:element>
<button onclick={f} aria-disabled="true">x</button>
<svelte:element this={tag} onclick={f} aria-disabled="true">x</svelte:element>
<button onclick={f} contenteditable>x</button>
<svelte:element this={tag} onclick={f} contenteditable>x</svelte:element>
<button onclick={f} contenteditable="false">x</button>
<svelte:element this={tag} onclick={f} contenteditable="false">x</svelte:element>
<button onclick={f} contenteditable={x}>x</button>
<svelte:element this={tag} onclick={f} contenteditable={x}>x</svelte:element>
<div onclick={f} role>x</div>
<p onclick={f} role>x</p>
<button onclick={f} role>x</button>
<svelte:element this={tag} onclick={f} role>x</svelte:element>
<div onclick={f} role={x}>x</div>
<p onclick={f} role={x}>x</p>
<button onclick={f} role={x}>x</button>
<svelte:element this={tag} onclick={f} role={x}>x</svelte:element>
<button onclick={f} role="">x</button>
<svelte:element this={tag} onclick={f} role="">x</svelte:element>
<div onclick={f} role="{x}">x</div>
<p onclick={f} role="{x}">x</p>
<button onclick={f} role="{x}">x</button>
<svelte:element this={tag} onclick={f} role="{x}">x</svelte:element>
<div onclick={f} role="link {x}">x</div>
<p onclick={f} role="link {x}">x</p>
<button onclick={f} role="link {x}">x</button>
<svelte:element this={tag} onclick={f} role="link {x}">x</svelte:element>
<button onclick={f} role="Bogus">x</button>
<svelte:element this={tag} onclick={f} role="Bogus">x</svelte:element>
<div onclick={f} role="none">x</div>
<p onclick={f} role="none">x</p>
<button onclick={f} role="none">x</button>
<svelte:element this={tag} onclick={f} role="none">x</svelte:element>
<div onclick={f} role="bogus none">x</div>
<p onclick={f} role="bogus none">x</p>
<button onclick={f} role="bogus none">x</button>
<svelte:element this={tag} onclick={f} role="bogus none">x</svelte:element>
<button onclick={f} role="link">x</button>
<svelte:element this={tag} onclick={f} role="link">x</svelte:element>
<button onclick={f} role="article">x</button>
<svelte:element this={tag} onclick={f} role="article">x</svelte:element>
<button onclick={f} role="generic">x</button>
<svelte:element this={tag} onclick={f} role="generic">x</svelte:element>
<button onclick={f} role="window">x</button>
<svelte:element this={tag} onclick={f} role="window">x</svelte:element>
<button onclick={f} tabindex="0">x</button>
<svelte:element this={tag} onclick={f} tabindex="0">x</svelte:element>
<button onclick={f} {@attach f}>x</button>
<svelte:element this={tag} onclick={f} {@attach f}>x</svelte:element>
