<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="rowheader">x</div>
<div role="rowheader" onclick={f} onkeydown={f}>x</div>
<span role="rowheader" onclick={f}>x</span>
<div role="rowheader" onmousedown={f} tabindex="0">x</div>
<div role="rowheader" onclick={f} aria-disabled="true">x</div>
<button role="rowheader">x</button>
<li role="rowheader">x</li>
<ul role="rowheader"></ul>
<input role="rowheader" type="checkbox">
<h1 role="rowheader">x</h1>
<a href="/a" role="rowheader">x</a>
<section aria-label="s" role="rowheader" onclick={f}>x</section>
<header role="rowheader">x</header>
<footer role="rowheader">x</footer>
<td role="rowheader" onclick={f}>x</td>
<th scope="row" role="rowheader">x</th>
<fieldset role="rowheader">x</fieldset>
<svelte:element this={tag} role="rowheader" onclick={f}>x</svelte:element>
