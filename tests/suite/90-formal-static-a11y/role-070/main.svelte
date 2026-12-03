<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-conclusion">x</div>
<div role="doc-conclusion" onclick={f} onkeydown={f}>x</div>
<span role="doc-conclusion" onclick={f}>x</span>
<div role="doc-conclusion" onmousedown={f} tabindex="0">x</div>
<div role="doc-conclusion" onclick={f} aria-disabled="true">x</div>
<button role="doc-conclusion">x</button>
<li role="doc-conclusion">x</li>
<ul role="doc-conclusion"></ul>
<input role="doc-conclusion" type="checkbox">
<h1 role="doc-conclusion">x</h1>
<a href="/a" role="doc-conclusion">x</a>
<section aria-label="s" role="doc-conclusion" onclick={f}>x</section>
<header role="doc-conclusion">x</header>
<footer role="doc-conclusion">x</footer>
<td role="doc-conclusion" onclick={f}>x</td>
<th scope="row" role="doc-conclusion">x</th>
<fieldset role="doc-conclusion">x</fieldset>
<svelte:element this={tag} role="doc-conclusion" onclick={f}>x</svelte:element>
