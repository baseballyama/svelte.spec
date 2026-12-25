<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div role=" widget" aria-sort="none">x</div>
<li role=" widget" aria-sort="none">x</li>
<svelte:element this={tag} role=" widget" aria-sort="none">x</svelte:element>
<div role="" aria-sort="none">x</div>
<li role="" aria-sort="none">x</li>
<svelte:element this={tag} role="" aria-sort="none">x</svelte:element>
<div role aria-sort="none">x</div>
<li role aria-sort="none">x</li>
<svelte:element this={tag} role aria-sort="none">x</svelte:element>
<div role={x} aria-sort="none">x</div>
<li role={x} aria-sort="none">x</li>
<svelte:element this={tag} role={x} aria-sort="none">x</svelte:element>
<div ROLE="link" aria-sort="none">x</div>
<li ROLE="link" aria-sort="none">x</li>
<svelte:element this={tag} ROLE="link" aria-sort="none">x</svelte:element>
<div role="link" ARIA-SORT="none">x</div>
<li role="link" ARIA-SORT="none">x</li>
<svelte:element this={tag} role="link" ARIA-SORT="none">x</svelte:element>
<div role="link" aria-nope="a">x</div>
<li role="link" aria-nope="a">x</li>
<svelte:element this={tag} role="link" aria-nope="a">x</svelte:element>
