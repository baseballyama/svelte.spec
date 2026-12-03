<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-pagebreak">x</div>
<div role="doc-pagebreak" onclick={f} onkeydown={f}>x</div>
<span role="doc-pagebreak" onclick={f}>x</span>
<div role="doc-pagebreak" onmousedown={f} tabindex="0">x</div>
<div role="doc-pagebreak" onclick={f} aria-disabled="true">x</div>
<button role="doc-pagebreak">x</button>
<li role="doc-pagebreak">x</li>
<ul role="doc-pagebreak"></ul>
<input role="doc-pagebreak" type="checkbox">
<h1 role="doc-pagebreak">x</h1>
<a href="/a" role="doc-pagebreak">x</a>
<section aria-label="s" role="doc-pagebreak" onclick={f}>x</section>
<header role="doc-pagebreak">x</header>
<footer role="doc-pagebreak">x</footer>
<td role="doc-pagebreak" onclick={f}>x</td>
<th scope="row" role="doc-pagebreak">x</th>
<fieldset role="doc-pagebreak">x</fieldset>
<svelte:element this={tag} role="doc-pagebreak" onclick={f}>x</svelte:element>
