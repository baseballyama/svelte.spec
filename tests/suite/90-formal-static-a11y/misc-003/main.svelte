<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div role="none" aria-label="x">x</div>
<div role="widget" aria-checked="true">x</div>
<div role="doc-pullquote" aria-hidden="true">x</div>
<svelte:element this={tag} role="presentation" aria-label="l">x</svelte:element>
<button aria-description="d">x</button>
<mark aria-description="d">x</mark>
<li ARIA-REQUIRED="true">x</li>
<div role="bogus" aria-checked="true">x</div>
<div role="switch" aria-checked="true" aria-required="true">x</div>
<input type="checkbox" aria-pressed="true">
<h1 aria-level="2" aria-checked="x">x</h1>
