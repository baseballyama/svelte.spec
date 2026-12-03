<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="input">x</div>
<div role="input" onclick={f} onkeydown={f}>x</div>
<span role="input" onclick={f}>x</span>
<div role="input" onmousedown={f} tabindex="0">x</div>
<div role="input" onclick={f} aria-disabled="true">x</div>
<button role="input">x</button>
<li role="input">x</li>
<ul role="input"></ul>
<input role="input" type="checkbox">
<h1 role="input">x</h1>
<a href="/a" role="input">x</a>
<section aria-label="s" role="input" onclick={f}>x</section>
<header role="input">x</header>
<footer role="input">x</footer>
<td role="input" onclick={f}>x</td>
<th scope="row" role="input">x</th>
<fieldset role="input">x</fieldset>
<svelte:element this={tag} role="input" onclick={f}>x</svelte:element>
