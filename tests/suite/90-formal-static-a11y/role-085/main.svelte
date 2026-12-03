<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-introduction">x</div>
<div role="doc-introduction" onclick={f} onkeydown={f}>x</div>
<span role="doc-introduction" onclick={f}>x</span>
<div role="doc-introduction" onmousedown={f} tabindex="0">x</div>
<div role="doc-introduction" onclick={f} aria-disabled="true">x</div>
<button role="doc-introduction">x</button>
<li role="doc-introduction">x</li>
<ul role="doc-introduction"></ul>
<input role="doc-introduction" type="checkbox">
<h1 role="doc-introduction">x</h1>
<a href="/a" role="doc-introduction">x</a>
<section aria-label="s" role="doc-introduction" onclick={f}>x</section>
<header role="doc-introduction">x</header>
<footer role="doc-introduction">x</footer>
<td role="doc-introduction" onclick={f}>x</td>
<th scope="row" role="doc-introduction">x</th>
<fieldset role="doc-introduction">x</fieldset>
<svelte:element this={tag} role="doc-introduction" onclick={f}>x</svelte:element>
