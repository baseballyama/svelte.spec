<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-errata">x</div>
<div role="doc-errata" onclick={f} onkeydown={f}>x</div>
<span role="doc-errata" onclick={f}>x</span>
<div role="doc-errata" onmousedown={f} tabindex="0">x</div>
<div role="doc-errata" onclick={f} aria-disabled="true">x</div>
<button role="doc-errata">x</button>
<li role="doc-errata">x</li>
<ul role="doc-errata"></ul>
<input role="doc-errata" type="checkbox">
<h1 role="doc-errata">x</h1>
<a href="/a" role="doc-errata">x</a>
<section aria-label="s" role="doc-errata" onclick={f}>x</section>
<header role="doc-errata">x</header>
<footer role="doc-errata">x</footer>
<td role="doc-errata" onclick={f}>x</td>
<th scope="row" role="doc-errata">x</th>
<fieldset role="doc-errata">x</fieldset>
<svelte:element this={tag} role="doc-errata" onclick={f}>x</svelte:element>
