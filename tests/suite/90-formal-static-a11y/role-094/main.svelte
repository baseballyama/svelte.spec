<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-pullquote">x</div>
<div role="doc-pullquote" onclick={f} onkeydown={f}>x</div>
<span role="doc-pullquote" onclick={f}>x</span>
<div role="doc-pullquote" onmousedown={f} tabindex="0">x</div>
<div role="doc-pullquote" onclick={f} aria-disabled="true">x</div>
<button role="doc-pullquote">x</button>
<li role="doc-pullquote">x</li>
<ul role="doc-pullquote"></ul>
<input role="doc-pullquote" type="checkbox">
<h1 role="doc-pullquote">x</h1>
<a href="/a" role="doc-pullquote">x</a>
<section aria-label="s" role="doc-pullquote" onclick={f}>x</section>
<header role="doc-pullquote">x</header>
<footer role="doc-pullquote">x</footer>
<td role="doc-pullquote" onclick={f}>x</td>
<th scope="row" role="doc-pullquote">x</th>
<fieldset role="doc-pullquote">x</fieldset>
<svelte:element this={tag} role="doc-pullquote" onclick={f}>x</svelte:element>
