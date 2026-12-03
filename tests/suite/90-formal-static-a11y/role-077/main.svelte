<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-epigraph">x</div>
<div role="doc-epigraph" onclick={f} onkeydown={f}>x</div>
<span role="doc-epigraph" onclick={f}>x</span>
<div role="doc-epigraph" onmousedown={f} tabindex="0">x</div>
<div role="doc-epigraph" onclick={f} aria-disabled="true">x</div>
<button role="doc-epigraph">x</button>
<li role="doc-epigraph">x</li>
<ul role="doc-epigraph"></ul>
<input role="doc-epigraph" type="checkbox">
<h1 role="doc-epigraph">x</h1>
<a href="/a" role="doc-epigraph">x</a>
<section aria-label="s" role="doc-epigraph" onclick={f}>x</section>
<header role="doc-epigraph">x</header>
<footer role="doc-epigraph">x</footer>
<td role="doc-epigraph" onclick={f}>x</td>
<th scope="row" role="doc-epigraph">x</th>
<fieldset role="doc-epigraph">x</fieldset>
<svelte:element this={tag} role="doc-epigraph" onclick={f}>x</svelte:element>
