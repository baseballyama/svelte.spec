<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="cell">x</div>
<div role="cell" onclick={f} onkeydown={f}>x</div>
<span role="cell" onclick={f}>x</span>
<div role="cell" onmousedown={f} tabindex="0">x</div>
<div role="cell" onclick={f} aria-disabled="true">x</div>
<button role="cell">x</button>
<li role="cell">x</li>
<ul role="cell"></ul>
<input role="cell" type="checkbox">
<h1 role="cell">x</h1>
<a href="/a" role="cell">x</a>
<section aria-label="s" role="cell" onclick={f}>x</section>
<header role="cell">x</header>
<footer role="cell">x</footer>
<td role="cell" onclick={f}>x</td>
<th scope="row" role="cell">x</th>
<fieldset role="cell">x</fieldset>
<svelte:element this={tag} role="cell" onclick={f}>x</svelte:element>
