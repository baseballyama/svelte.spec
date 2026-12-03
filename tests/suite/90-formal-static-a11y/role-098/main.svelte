<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-toc">x</div>
<div role="doc-toc" onclick={f} onkeydown={f}>x</div>
<span role="doc-toc" onclick={f}>x</span>
<div role="doc-toc" onmousedown={f} tabindex="0">x</div>
<div role="doc-toc" onclick={f} aria-disabled="true">x</div>
<button role="doc-toc">x</button>
<li role="doc-toc">x</li>
<ul role="doc-toc"></ul>
<input role="doc-toc" type="checkbox">
<h1 role="doc-toc">x</h1>
<a href="/a" role="doc-toc">x</a>
<section aria-label="s" role="doc-toc" onclick={f}>x</section>
<header role="doc-toc">x</header>
<footer role="doc-toc">x</footer>
<td role="doc-toc" onclick={f}>x</td>
<th scope="row" role="doc-toc">x</th>
<fieldset role="doc-toc">x</fieldset>
<svelte:element this={tag} role="doc-toc" onclick={f}>x</svelte:element>
