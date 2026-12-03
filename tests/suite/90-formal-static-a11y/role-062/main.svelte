<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-abstract">x</div>
<div role="doc-abstract" onclick={f} onkeydown={f}>x</div>
<span role="doc-abstract" onclick={f}>x</span>
<div role="doc-abstract" onmousedown={f} tabindex="0">x</div>
<div role="doc-abstract" onclick={f} aria-disabled="true">x</div>
<button role="doc-abstract">x</button>
<li role="doc-abstract">x</li>
<ul role="doc-abstract"></ul>
<input role="doc-abstract" type="checkbox">
<h1 role="doc-abstract">x</h1>
<a href="/a" role="doc-abstract">x</a>
<section aria-label="s" role="doc-abstract" onclick={f}>x</section>
<header role="doc-abstract">x</header>
<footer role="doc-abstract">x</footer>
<td role="doc-abstract" onclick={f}>x</td>
<th scope="row" role="doc-abstract">x</th>
<fieldset role="doc-abstract">x</fieldset>
<svelte:element this={tag} role="doc-abstract" onclick={f}>x</svelte:element>
