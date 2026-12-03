<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-glossary">x</div>
<div role="doc-glossary" onclick={f} onkeydown={f}>x</div>
<span role="doc-glossary" onclick={f}>x</span>
<div role="doc-glossary" onmousedown={f} tabindex="0">x</div>
<div role="doc-glossary" onclick={f} aria-disabled="true">x</div>
<button role="doc-glossary">x</button>
<li role="doc-glossary">x</li>
<ul role="doc-glossary"></ul>
<input role="doc-glossary" type="checkbox">
<h1 role="doc-glossary">x</h1>
<a href="/a" role="doc-glossary">x</a>
<section aria-label="s" role="doc-glossary" onclick={f}>x</section>
<header role="doc-glossary">x</header>
<footer role="doc-glossary">x</footer>
<td role="doc-glossary" onclick={f}>x</td>
<th scope="row" role="doc-glossary">x</th>
<fieldset role="doc-glossary">x</fieldset>
<svelte:element this={tag} role="doc-glossary" onclick={f}>x</svelte:element>
