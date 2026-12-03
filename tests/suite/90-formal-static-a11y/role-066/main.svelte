<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-biblioentry">x</div>
<div role="doc-biblioentry" onclick={f} onkeydown={f}>x</div>
<span role="doc-biblioentry" onclick={f}>x</span>
<div role="doc-biblioentry" onmousedown={f} tabindex="0">x</div>
<div role="doc-biblioentry" onclick={f} aria-disabled="true">x</div>
<button role="doc-biblioentry">x</button>
<li role="doc-biblioentry">x</li>
<ul role="doc-biblioentry"></ul>
<input role="doc-biblioentry" type="checkbox">
<h1 role="doc-biblioentry">x</h1>
<a href="/a" role="doc-biblioentry">x</a>
<section aria-label="s" role="doc-biblioentry" onclick={f}>x</section>
<header role="doc-biblioentry">x</header>
<footer role="doc-biblioentry">x</footer>
<td role="doc-biblioentry" onclick={f}>x</td>
<th scope="row" role="doc-biblioentry">x</th>
<fieldset role="doc-biblioentry">x</fieldset>
<svelte:element this={tag} role="doc-biblioentry" onclick={f}>x</svelte:element>
