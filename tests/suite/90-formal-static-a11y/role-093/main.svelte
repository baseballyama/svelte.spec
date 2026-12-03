<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-prologue">x</div>
<div role="doc-prologue" onclick={f} onkeydown={f}>x</div>
<span role="doc-prologue" onclick={f}>x</span>
<div role="doc-prologue" onmousedown={f} tabindex="0">x</div>
<div role="doc-prologue" onclick={f} aria-disabled="true">x</div>
<button role="doc-prologue">x</button>
<li role="doc-prologue">x</li>
<ul role="doc-prologue"></ul>
<input role="doc-prologue" type="checkbox">
<h1 role="doc-prologue">x</h1>
<a href="/a" role="doc-prologue">x</a>
<section aria-label="s" role="doc-prologue" onclick={f}>x</section>
<header role="doc-prologue">x</header>
<footer role="doc-prologue">x</footer>
<td role="doc-prologue" onclick={f}>x</td>
<th scope="row" role="doc-prologue">x</th>
<fieldset role="doc-prologue">x</fieldset>
<svelte:element this={tag} role="doc-prologue" onclick={f}>x</svelte:element>
