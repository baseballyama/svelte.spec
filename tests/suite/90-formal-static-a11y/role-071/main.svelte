<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-cover">x</div>
<div role="doc-cover" onclick={f} onkeydown={f}>x</div>
<span role="doc-cover" onclick={f}>x</span>
<div role="doc-cover" onmousedown={f} tabindex="0">x</div>
<div role="doc-cover" onclick={f} aria-disabled="true">x</div>
<button role="doc-cover">x</button>
<li role="doc-cover">x</li>
<ul role="doc-cover"></ul>
<input role="doc-cover" type="checkbox">
<h1 role="doc-cover">x</h1>
<a href="/a" role="doc-cover">x</a>
<section aria-label="s" role="doc-cover" onclick={f}>x</section>
<header role="doc-cover">x</header>
<footer role="doc-cover">x</footer>
<td role="doc-cover" onclick={f}>x</td>
<th scope="row" role="doc-cover">x</th>
<fieldset role="doc-cover">x</fieldset>
<svelte:element this={tag} role="doc-cover" onclick={f}>x</svelte:element>
