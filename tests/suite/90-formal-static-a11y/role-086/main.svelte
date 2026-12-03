<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-notice">x</div>
<div role="doc-notice" onclick={f} onkeydown={f}>x</div>
<span role="doc-notice" onclick={f}>x</span>
<div role="doc-notice" onmousedown={f} tabindex="0">x</div>
<div role="doc-notice" onclick={f} aria-disabled="true">x</div>
<button role="doc-notice">x</button>
<li role="doc-notice">x</li>
<ul role="doc-notice"></ul>
<input role="doc-notice" type="checkbox">
<h1 role="doc-notice">x</h1>
<a href="/a" role="doc-notice">x</a>
<section aria-label="s" role="doc-notice" onclick={f}>x</section>
<header role="doc-notice">x</header>
<footer role="doc-notice">x</footer>
<td role="doc-notice" onclick={f}>x</td>
<th scope="row" role="doc-notice">x</th>
<fieldset role="doc-notice">x</fieldset>
<svelte:element this={tag} role="doc-notice" onclick={f}>x</svelte:element>
