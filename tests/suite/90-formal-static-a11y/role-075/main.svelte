<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-endnote">x</div>
<div role="doc-endnote" onclick={f} onkeydown={f}>x</div>
<span role="doc-endnote" onclick={f}>x</span>
<div role="doc-endnote" onmousedown={f} tabindex="0">x</div>
<div role="doc-endnote" onclick={f} aria-disabled="true">x</div>
<button role="doc-endnote">x</button>
<li role="doc-endnote">x</li>
<ul role="doc-endnote"></ul>
<input role="doc-endnote" type="checkbox">
<h1 role="doc-endnote">x</h1>
<a href="/a" role="doc-endnote">x</a>
<section aria-label="s" role="doc-endnote" onclick={f}>x</section>
<header role="doc-endnote">x</header>
<footer role="doc-endnote">x</footer>
<td role="doc-endnote" onclick={f}>x</td>
<th scope="row" role="doc-endnote">x</th>
<fieldset role="doc-endnote">x</fieldset>
<svelte:element this={tag} role="doc-endnote" onclick={f}>x</svelte:element>
