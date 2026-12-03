<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-backlink">x</div>
<div role="doc-backlink" onclick={f} onkeydown={f}>x</div>
<span role="doc-backlink" onclick={f}>x</span>
<div role="doc-backlink" onmousedown={f} tabindex="0">x</div>
<div role="doc-backlink" onclick={f} aria-disabled="true">x</div>
<button role="doc-backlink">x</button>
<li role="doc-backlink">x</li>
<ul role="doc-backlink"></ul>
<input role="doc-backlink" type="checkbox">
<h1 role="doc-backlink">x</h1>
<a href="/a" role="doc-backlink">x</a>
<section aria-label="s" role="doc-backlink" onclick={f}>x</section>
<header role="doc-backlink">x</header>
<footer role="doc-backlink">x</footer>
<td role="doc-backlink" onclick={f}>x</td>
<th scope="row" role="doc-backlink">x</th>
<fieldset role="doc-backlink">x</fieldset>
<svelte:element this={tag} role="doc-backlink" onclick={f}>x</svelte:element>
