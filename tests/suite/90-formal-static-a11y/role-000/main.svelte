<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="command">x</div>
<div role="command" onclick={f} onkeydown={f}>x</div>
<span role="command" onclick={f}>x</span>
<div role="command" onmousedown={f} tabindex="0">x</div>
<div role="command" onclick={f} aria-disabled="true">x</div>
<button role="command">x</button>
<li role="command">x</li>
<ul role="command"></ul>
<input role="command" type="checkbox">
<h1 role="command">x</h1>
<a href="/a" role="command">x</a>
<section aria-label="s" role="command" onclick={f}>x</section>
<header role="command">x</header>
<footer role="command">x</footer>
<td role="command" onclick={f}>x</td>
<th scope="row" role="command">x</th>
<fieldset role="command">x</fieldset>
<svelte:element this={tag} role="command" onclick={f}>x</svelte:element>
