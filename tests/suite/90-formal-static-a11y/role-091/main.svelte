<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-part">x</div>
<div role="doc-part" onclick={f} onkeydown={f}>x</div>
<span role="doc-part" onclick={f}>x</span>
<div role="doc-part" onmousedown={f} tabindex="0">x</div>
<div role="doc-part" onclick={f} aria-disabled="true">x</div>
<button role="doc-part">x</button>
<li role="doc-part">x</li>
<ul role="doc-part"></ul>
<input role="doc-part" type="checkbox">
<h1 role="doc-part">x</h1>
<a href="/a" role="doc-part">x</a>
<section aria-label="s" role="doc-part" onclick={f}>x</section>
<header role="doc-part">x</header>
<footer role="doc-part">x</footer>
<td role="doc-part" onclick={f}>x</td>
<th scope="row" role="doc-part">x</th>
<fieldset role="doc-part">x</fieldset>
<svelte:element this={tag} role="doc-part" onclick={f}>x</svelte:element>
