<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="log">x</div>
<div role="log" onclick={f} onkeydown={f}>x</div>
<span role="log" onclick={f}>x</span>
<div role="log" onmousedown={f} tabindex="0">x</div>
<div role="log" onclick={f} aria-disabled="true">x</div>
<button role="log">x</button>
<li role="log">x</li>
<ul role="log"></ul>
<input role="log" type="checkbox">
<h1 role="log">x</h1>
<a href="/a" role="log">x</a>
<section aria-label="s" role="log" onclick={f}>x</section>
<header role="log">x</header>
<footer role="log">x</footer>
<td role="log" onclick={f}>x</td>
<th scope="row" role="log">x</th>
<fieldset role="log">x</fieldset>
<svelte:element this={tag} role="log" onclick={f}>x</svelte:element>
