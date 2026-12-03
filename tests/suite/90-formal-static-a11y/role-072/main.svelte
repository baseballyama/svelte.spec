<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-credit">x</div>
<div role="doc-credit" onclick={f} onkeydown={f}>x</div>
<span role="doc-credit" onclick={f}>x</span>
<div role="doc-credit" onmousedown={f} tabindex="0">x</div>
<div role="doc-credit" onclick={f} aria-disabled="true">x</div>
<button role="doc-credit">x</button>
<li role="doc-credit">x</li>
<ul role="doc-credit"></ul>
<input role="doc-credit" type="checkbox">
<h1 role="doc-credit">x</h1>
<a href="/a" role="doc-credit">x</a>
<section aria-label="s" role="doc-credit" onclick={f}>x</section>
<header role="doc-credit">x</header>
<footer role="doc-credit">x</footer>
<td role="doc-credit" onclick={f}>x</td>
<th scope="row" role="doc-credit">x</th>
<fieldset role="doc-credit">x</fieldset>
<svelte:element this={tag} role="doc-credit" onclick={f}>x</svelte:element>
