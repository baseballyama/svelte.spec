<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="slider">x</div>
<div role="slider" onclick={f} onkeydown={f}>x</div>
<span role="slider" onclick={f}>x</span>
<div role="slider" onmousedown={f} tabindex="0">x</div>
<div role="slider" onclick={f} aria-disabled="true">x</div>
<button role="slider">x</button>
<li role="slider">x</li>
<ul role="slider"></ul>
<input role="slider" type="checkbox">
<h1 role="slider">x</h1>
<a href="/a" role="slider">x</a>
<section aria-label="s" role="slider" onclick={f}>x</section>
<header role="slider">x</header>
<footer role="slider">x</footer>
<td role="slider" onclick={f}>x</td>
<th scope="row" role="slider">x</th>
<fieldset role="slider">x</fieldset>
<svelte:element this={tag} role="slider" onclick={f}>x</svelte:element>
