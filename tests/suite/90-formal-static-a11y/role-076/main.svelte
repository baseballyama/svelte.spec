<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-endnotes">x</div>
<div role="doc-endnotes" onclick={f} onkeydown={f}>x</div>
<span role="doc-endnotes" onclick={f}>x</span>
<div role="doc-endnotes" onmousedown={f} tabindex="0">x</div>
<div role="doc-endnotes" onclick={f} aria-disabled="true">x</div>
<button role="doc-endnotes">x</button>
<li role="doc-endnotes">x</li>
<ul role="doc-endnotes"></ul>
<input role="doc-endnotes" type="checkbox">
<h1 role="doc-endnotes">x</h1>
<a href="/a" role="doc-endnotes">x</a>
<section aria-label="s" role="doc-endnotes" onclick={f}>x</section>
<header role="doc-endnotes">x</header>
<footer role="doc-endnotes">x</footer>
<td role="doc-endnotes" onclick={f}>x</td>
<th scope="row" role="doc-endnotes">x</th>
<fieldset role="doc-endnotes">x</fieldset>
<svelte:element this={tag} role="doc-endnotes" onclick={f}>x</svelte:element>
