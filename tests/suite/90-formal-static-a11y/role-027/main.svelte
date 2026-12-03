<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="menu">x</div>
<div role="menu" onclick={f} onkeydown={f}>x</div>
<span role="menu" onclick={f}>x</span>
<div role="menu" onmousedown={f} tabindex="0">x</div>
<div role="menu" onclick={f} aria-disabled="true">x</div>
<button role="menu">x</button>
<li role="menu">x</li>
<ul role="menu"></ul>
<input role="menu" type="checkbox">
<h1 role="menu">x</h1>
<a href="/a" role="menu">x</a>
<section aria-label="s" role="menu" onclick={f}>x</section>
<header role="menu">x</header>
<footer role="menu">x</footer>
<td role="menu" onclick={f}>x</td>
<th scope="row" role="menu">x</th>
<fieldset role="menu">x</fieldset>
<svelte:element this={tag} role="menu" onclick={f}>x</svelte:element>
