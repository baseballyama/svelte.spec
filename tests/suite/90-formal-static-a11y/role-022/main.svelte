<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-noteref">x</div>
<div role="doc-noteref" onclick={f} onkeydown={f}>x</div>
<span role="doc-noteref" onclick={f}>x</span>
<div role="doc-noteref" onmousedown={f} tabindex="0">x</div>
<div role="doc-noteref" onclick={f} aria-disabled="true">x</div>
<button role="doc-noteref">x</button>
<li role="doc-noteref">x</li>
<ul role="doc-noteref"></ul>
<input role="doc-noteref" type="checkbox">
<h1 role="doc-noteref">x</h1>
<a href="/a" role="doc-noteref">x</a>
<section aria-label="s" role="doc-noteref" onclick={f}>x</section>
<header role="doc-noteref">x</header>
<footer role="doc-noteref">x</footer>
<td role="doc-noteref" onclick={f}>x</td>
<th scope="row" role="doc-noteref">x</th>
<fieldset role="doc-noteref">x</fieldset>
<svelte:element this={tag} role="doc-noteref" onclick={f}>x</svelte:element>
