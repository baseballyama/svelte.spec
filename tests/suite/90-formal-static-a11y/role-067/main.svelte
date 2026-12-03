<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-bibliography">x</div>
<div role="doc-bibliography" onclick={f} onkeydown={f}>x</div>
<span role="doc-bibliography" onclick={f}>x</span>
<div role="doc-bibliography" onmousedown={f} tabindex="0">x</div>
<div role="doc-bibliography" onclick={f} aria-disabled="true">x</div>
<button role="doc-bibliography">x</button>
<li role="doc-bibliography">x</li>
<ul role="doc-bibliography"></ul>
<input role="doc-bibliography" type="checkbox">
<h1 role="doc-bibliography">x</h1>
<a href="/a" role="doc-bibliography">x</a>
<section aria-label="s" role="doc-bibliography" onclick={f}>x</section>
<header role="doc-bibliography">x</header>
<footer role="doc-bibliography">x</footer>
<td role="doc-bibliography" onclick={f}>x</td>
<th scope="row" role="doc-bibliography">x</th>
<fieldset role="doc-bibliography">x</fieldset>
<svelte:element this={tag} role="doc-bibliography" onclick={f}>x</svelte:element>
