<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="time">x</div>
<div role="time" onclick={f} onkeydown={f}>x</div>
<span role="time" onclick={f}>x</span>
<div role="time" onmousedown={f} tabindex="0">x</div>
<div role="time" onclick={f} aria-disabled="true">x</div>
<button role="time">x</button>
<li role="time">x</li>
<ul role="time"></ul>
<input role="time" type="checkbox">
<h1 role="time">x</h1>
<a href="/a" role="time">x</a>
<section aria-label="s" role="time" onclick={f}>x</section>
<header role="time">x</header>
<footer role="time">x</footer>
<td role="time" onclick={f}>x</td>
<th scope="row" role="time">x</th>
<fieldset role="time">x</fieldset>
<svelte:element this={tag} role="time" onclick={f}>x</svelte:element>
