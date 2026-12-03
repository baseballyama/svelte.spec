<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="rowgroup">x</div>
<div role="rowgroup" onclick={f} onkeydown={f}>x</div>
<span role="rowgroup" onclick={f}>x</span>
<div role="rowgroup" onmousedown={f} tabindex="0">x</div>
<div role="rowgroup" onclick={f} aria-disabled="true">x</div>
<button role="rowgroup">x</button>
<li role="rowgroup">x</li>
<ul role="rowgroup"></ul>
<input role="rowgroup" type="checkbox">
<h1 role="rowgroup">x</h1>
<a href="/a" role="rowgroup">x</a>
<section aria-label="s" role="rowgroup" onclick={f}>x</section>
<header role="rowgroup">x</header>
<footer role="rowgroup">x</footer>
<td role="rowgroup" onclick={f}>x</td>
<th scope="row" role="rowgroup">x</th>
<fieldset role="rowgroup">x</fieldset>
<svelte:element this={tag} role="rowgroup" onclick={f}>x</svelte:element>
