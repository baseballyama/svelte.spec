<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-biblioref">x</div>
<div role="doc-biblioref" onclick={f} onkeydown={f}>x</div>
<span role="doc-biblioref" onclick={f}>x</span>
<div role="doc-biblioref" onmousedown={f} tabindex="0">x</div>
<div role="doc-biblioref" onclick={f} aria-disabled="true">x</div>
<button role="doc-biblioref">x</button>
<li role="doc-biblioref">x</li>
<ul role="doc-biblioref"></ul>
<input role="doc-biblioref" type="checkbox">
<h1 role="doc-biblioref">x</h1>
<a href="/a" role="doc-biblioref">x</a>
<section aria-label="s" role="doc-biblioref" onclick={f}>x</section>
<header role="doc-biblioref">x</header>
<footer role="doc-biblioref">x</footer>
<td role="doc-biblioref" onclick={f}>x</td>
<th scope="row" role="doc-biblioref">x</th>
<fieldset role="doc-biblioref">x</fieldset>
<svelte:element this={tag} role="doc-biblioref" onclick={f}>x</svelte:element>
