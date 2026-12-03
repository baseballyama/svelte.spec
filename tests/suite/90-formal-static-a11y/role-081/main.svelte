<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-footnote">x</div>
<div role="doc-footnote" onclick={f} onkeydown={f}>x</div>
<span role="doc-footnote" onclick={f}>x</span>
<div role="doc-footnote" onmousedown={f} tabindex="0">x</div>
<div role="doc-footnote" onclick={f} aria-disabled="true">x</div>
<button role="doc-footnote">x</button>
<li role="doc-footnote">x</li>
<ul role="doc-footnote"></ul>
<input role="doc-footnote" type="checkbox">
<h1 role="doc-footnote">x</h1>
<a href="/a" role="doc-footnote">x</a>
<section aria-label="s" role="doc-footnote" onclick={f}>x</section>
<header role="doc-footnote">x</header>
<footer role="doc-footnote">x</footer>
<td role="doc-footnote" onclick={f}>x</td>
<th scope="row" role="doc-footnote">x</th>
<fieldset role="doc-footnote">x</fieldset>
<svelte:element this={tag} role="doc-footnote" onclick={f}>x</svelte:element>
