<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="Button">x</div>
<div role="Button" onclick={f} onkeydown={f}>x</div>
<span role="Button" onclick={f}>x</span>
<div role="Button" onmousedown={f} tabindex="0">x</div>
<div role="Button" onclick={f} aria-disabled="true">x</div>
<button role="Button">x</button>
<li role="Button">x</li>
<ul role="Button"></ul>
<input role="Button" type="checkbox">
<h1 role="Button">x</h1>
<a href="/a" role="Button">x</a>
<section aria-label="s" role="Button" onclick={f}>x</section>
<header role="Button">x</header>
<footer role="Button">x</footer>
<td role="Button" onclick={f}>x</td>
<th scope="row" role="Button">x</th>
<fieldset role="Button">x</fieldset>
<svelte:element this={tag} role="Button" onclick={f}>x</svelte:element>
