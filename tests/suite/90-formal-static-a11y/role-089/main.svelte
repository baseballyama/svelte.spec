<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-pageheader">x</div>
<div role="doc-pageheader" onclick={f} onkeydown={f}>x</div>
<span role="doc-pageheader" onclick={f}>x</span>
<div role="doc-pageheader" onmousedown={f} tabindex="0">x</div>
<div role="doc-pageheader" onclick={f} aria-disabled="true">x</div>
<button role="doc-pageheader">x</button>
<li role="doc-pageheader">x</li>
<ul role="doc-pageheader"></ul>
<input role="doc-pageheader" type="checkbox">
<h1 role="doc-pageheader">x</h1>
<a href="/a" role="doc-pageheader">x</a>
<section aria-label="s" role="doc-pageheader" onclick={f}>x</section>
<header role="doc-pageheader">x</header>
<footer role="doc-pageheader">x</footer>
<td role="doc-pageheader" onclick={f}>x</td>
<th scope="row" role="doc-pageheader">x</th>
<fieldset role="doc-pageheader">x</fieldset>
<svelte:element this={tag} role="doc-pageheader" onclick={f}>x</svelte:element>
