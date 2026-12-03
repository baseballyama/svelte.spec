<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-glossref">x</div>
<div role="doc-glossref" onclick={f} onkeydown={f}>x</div>
<span role="doc-glossref" onclick={f}>x</span>
<div role="doc-glossref" onmousedown={f} tabindex="0">x</div>
<div role="doc-glossref" onclick={f} aria-disabled="true">x</div>
<button role="doc-glossref">x</button>
<li role="doc-glossref">x</li>
<ul role="doc-glossref"></ul>
<input role="doc-glossref" type="checkbox">
<h1 role="doc-glossref">x</h1>
<a href="/a" role="doc-glossref">x</a>
<section aria-label="s" role="doc-glossref" onclick={f}>x</section>
<header role="doc-glossref">x</header>
<footer role="doc-glossref">x</footer>
<td role="doc-glossref" onclick={f}>x</td>
<th scope="row" role="doc-glossref">x</th>
<fieldset role="doc-glossref">x</fieldset>
<svelte:element this={tag} role="doc-glossref" onclick={f}>x</svelte:element>
