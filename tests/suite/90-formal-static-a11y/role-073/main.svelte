<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-credits">x</div>
<div role="doc-credits" onclick={f} onkeydown={f}>x</div>
<span role="doc-credits" onclick={f}>x</span>
<div role="doc-credits" onmousedown={f} tabindex="0">x</div>
<div role="doc-credits" onclick={f} aria-disabled="true">x</div>
<button role="doc-credits">x</button>
<li role="doc-credits">x</li>
<ul role="doc-credits"></ul>
<input role="doc-credits" type="checkbox">
<h1 role="doc-credits">x</h1>
<a href="/a" role="doc-credits">x</a>
<section aria-label="s" role="doc-credits" onclick={f}>x</section>
<header role="doc-credits">x</header>
<footer role="doc-credits">x</footer>
<td role="doc-credits" onclick={f}>x</td>
<th scope="row" role="doc-credits">x</th>
<fieldset role="doc-credits">x</fieldset>
<svelte:element this={tag} role="doc-credits" onclick={f}>x</svelte:element>
