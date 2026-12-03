<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-index">x</div>
<div role="doc-index" onclick={f} onkeydown={f}>x</div>
<span role="doc-index" onclick={f}>x</span>
<div role="doc-index" onmousedown={f} tabindex="0">x</div>
<div role="doc-index" onclick={f} aria-disabled="true">x</div>
<button role="doc-index">x</button>
<li role="doc-index">x</li>
<ul role="doc-index"></ul>
<input role="doc-index" type="checkbox">
<h1 role="doc-index">x</h1>
<a href="/a" role="doc-index">x</a>
<section aria-label="s" role="doc-index" onclick={f}>x</section>
<header role="doc-index">x</header>
<footer role="doc-index">x</footer>
<td role="doc-index" onclick={f}>x</td>
<th scope="row" role="doc-index">x</th>
<fieldset role="doc-index">x</fieldset>
<svelte:element this={tag} role="doc-index" onclick={f}>x</svelte:element>
