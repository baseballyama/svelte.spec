<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-appendix">x</div>
<div role="doc-appendix" onclick={f} onkeydown={f}>x</div>
<span role="doc-appendix" onclick={f}>x</span>
<div role="doc-appendix" onmousedown={f} tabindex="0">x</div>
<div role="doc-appendix" onclick={f} aria-disabled="true">x</div>
<button role="doc-appendix">x</button>
<li role="doc-appendix">x</li>
<ul role="doc-appendix"></ul>
<input role="doc-appendix" type="checkbox">
<h1 role="doc-appendix">x</h1>
<a href="/a" role="doc-appendix">x</a>
<section aria-label="s" role="doc-appendix" onclick={f}>x</section>
<header role="doc-appendix">x</header>
<footer role="doc-appendix">x</footer>
<td role="doc-appendix" onclick={f}>x</td>
<th scope="row" role="doc-appendix">x</th>
<fieldset role="doc-appendix">x</fieldset>
<svelte:element this={tag} role="doc-appendix" onclick={f}>x</svelte:element>
