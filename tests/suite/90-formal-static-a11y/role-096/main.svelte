<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-subtitle">x</div>
<div role="doc-subtitle" onclick={f} onkeydown={f}>x</div>
<span role="doc-subtitle" onclick={f}>x</span>
<div role="doc-subtitle" onmousedown={f} tabindex="0">x</div>
<div role="doc-subtitle" onclick={f} aria-disabled="true">x</div>
<button role="doc-subtitle">x</button>
<li role="doc-subtitle">x</li>
<ul role="doc-subtitle"></ul>
<input role="doc-subtitle" type="checkbox">
<h1 role="doc-subtitle">x</h1>
<a href="/a" role="doc-subtitle">x</a>
<section aria-label="s" role="doc-subtitle" onclick={f}>x</section>
<header role="doc-subtitle">x</header>
<footer role="doc-subtitle">x</footer>
<td role="doc-subtitle" onclick={f}>x</td>
<th scope="row" role="doc-subtitle">x</th>
<fieldset role="doc-subtitle">x</fieldset>
<svelte:element this={tag} role="doc-subtitle" onclick={f}>x</svelte:element>
