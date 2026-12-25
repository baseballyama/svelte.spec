<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div role="switch checkbox" aria-sort="none">x</div>
<li role="switch checkbox" aria-sort="none">x</li>
<svelte:element this={tag} role="switch checkbox" aria-sort="none">x</svelte:element>
<div role="bogus link" aria-sort="none">x</div>
<li role="bogus link" aria-sort="none">x</li>
<svelte:element this={tag} role="bogus link" aria-sort="none">x</svelte:element>
<div role="LINK" aria-sort="none">x</div>
<li role="LINK" aria-sort="none">x</li>
<svelte:element this={tag} role="LINK" aria-sort="none">x</svelte:element>
<div role="widget link" aria-sort="none">x</div>
<li role="widget link" aria-sort="none">x</li>
<svelte:element this={tag} role="widget link" aria-sort="none">x</svelte:element>
<div role="widget" aria-sort="none">x</div>
<li role="widget" aria-sort="none">x</li>
<svelte:element this={tag} role="widget" aria-sort="none">x</svelte:element>
<div role="link" aria-sort={x}>x</div>
<li role="link" aria-sort={x}>x</li>
<svelte:element this={tag} role="link" aria-sort={x}>x</svelte:element>
<div role="link" aria-sort>x</div>
<li role="link" aria-sort>x</li>
<svelte:element this={tag} role="link" aria-sort>x</svelte:element>
<div role="link" aria-sort="none" {...rest}>x</div>
<li role="link" aria-sort="none" {...rest}>x</li>
<svelte:element this={tag} role="link" aria-sort="none" {...rest}>x</svelte:element>
<div role="none" aria-label="a" aria-sort="none">x</div>
<li role="none" aria-label="a" aria-sort="none">x</li>
<svelte:element this={tag} role="none" aria-label="a" aria-sort="none">x</svelte:element>
