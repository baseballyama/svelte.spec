<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="spinbutton">x</div>
<div role="spinbutton" onclick={f} onkeydown={f}>x</div>
<span role="spinbutton" onclick={f}>x</span>
<div role="spinbutton" onmousedown={f} tabindex="0">x</div>
<div role="spinbutton" onclick={f} aria-disabled="true">x</div>
<button role="spinbutton">x</button>
<li role="spinbutton">x</li>
<ul role="spinbutton"></ul>
<input role="spinbutton" type="checkbox">
<h1 role="spinbutton">x</h1>
<a href="/a" role="spinbutton">x</a>
<section aria-label="s" role="spinbutton" onclick={f}>x</section>
<header role="spinbutton">x</header>
<footer role="spinbutton">x</footer>
<td role="spinbutton" onclick={f}>x</td>
<th scope="row" role="spinbutton">x</th>
<fieldset role="spinbutton">x</fieldset>
<svelte:element this={tag} role="spinbutton" onclick={f}>x</svelte:element>
