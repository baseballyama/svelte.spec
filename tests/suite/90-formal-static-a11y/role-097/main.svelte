<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-tip">x</div>
<div role="doc-tip" onclick={f} onkeydown={f}>x</div>
<span role="doc-tip" onclick={f}>x</span>
<div role="doc-tip" onmousedown={f} tabindex="0">x</div>
<div role="doc-tip" onclick={f} aria-disabled="true">x</div>
<button role="doc-tip">x</button>
<li role="doc-tip">x</li>
<ul role="doc-tip"></ul>
<input role="doc-tip" type="checkbox">
<h1 role="doc-tip">x</h1>
<a href="/a" role="doc-tip">x</a>
<section aria-label="s" role="doc-tip" onclick={f}>x</section>
<header role="doc-tip">x</header>
<footer role="doc-tip">x</footer>
<td role="doc-tip" onclick={f}>x</td>
<th scope="row" role="doc-tip">x</th>
<fieldset role="doc-tip">x</fieldset>
<svelte:element this={tag} role="doc-tip" onclick={f}>x</svelte:element>
