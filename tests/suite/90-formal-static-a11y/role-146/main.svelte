<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role=" button">x</div>
<div role=" button" onclick={f} onkeydown={f}>x</div>
<span role=" button" onclick={f}>x</span>
<div role=" button" onmousedown={f} tabindex="0">x</div>
<div role=" button" onclick={f} aria-disabled="true">x</div>
<button role=" button">x</button>
<li role=" button">x</li>
<ul role=" button"></ul>
<input role=" button" type="checkbox">
<h1 role=" button">x</h1>
<a href="/a" role=" button">x</a>
<section aria-label="s" role=" button" onclick={f}>x</section>
<header role=" button">x</header>
<footer role=" button">x</footer>
<td role=" button" onclick={f}>x</td>
<th scope="row" role=" button">x</th>
<fieldset role=" button">x</fieldset>
<svelte:element this={tag} role=" button" onclick={f}>x</svelte:element>
