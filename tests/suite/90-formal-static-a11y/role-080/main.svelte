<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-example">x</div>
<div role="doc-example" onclick={f} onkeydown={f}>x</div>
<span role="doc-example" onclick={f}>x</span>
<div role="doc-example" onmousedown={f} tabindex="0">x</div>
<div role="doc-example" onclick={f} aria-disabled="true">x</div>
<button role="doc-example">x</button>
<li role="doc-example">x</li>
<ul role="doc-example"></ul>
<input role="doc-example" type="checkbox">
<h1 role="doc-example">x</h1>
<a href="/a" role="doc-example">x</a>
<section aria-label="s" role="doc-example" onclick={f}>x</section>
<header role="doc-example">x</header>
<footer role="doc-example">x</footer>
<td role="doc-example" onclick={f}>x</td>
<th scope="row" role="doc-example">x</th>
<fieldset role="doc-example">x</fieldset>
<svelte:element this={tag} role="doc-example" onclick={f}>x</svelte:element>
