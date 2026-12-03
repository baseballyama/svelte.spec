<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-pagelist">x</div>
<div role="doc-pagelist" onclick={f} onkeydown={f}>x</div>
<span role="doc-pagelist" onclick={f}>x</span>
<div role="doc-pagelist" onmousedown={f} tabindex="0">x</div>
<div role="doc-pagelist" onclick={f} aria-disabled="true">x</div>
<button role="doc-pagelist">x</button>
<li role="doc-pagelist">x</li>
<ul role="doc-pagelist"></ul>
<input role="doc-pagelist" type="checkbox">
<h1 role="doc-pagelist">x</h1>
<a href="/a" role="doc-pagelist">x</a>
<section aria-label="s" role="doc-pagelist" onclick={f}>x</section>
<header role="doc-pagelist">x</header>
<footer role="doc-pagelist">x</footer>
<td role="doc-pagelist" onclick={f}>x</td>
<th scope="row" role="doc-pagelist">x</th>
<fieldset role="doc-pagelist">x</fieldset>
<svelte:element this={tag} role="doc-pagelist" onclick={f}>x</svelte:element>
