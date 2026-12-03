<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="strong">x</div>
<div role="strong" onclick={f} onkeydown={f}>x</div>
<span role="strong" onclick={f}>x</span>
<div role="strong" onmousedown={f} tabindex="0">x</div>
<div role="strong" onclick={f} aria-disabled="true">x</div>
<button role="strong">x</button>
<li role="strong">x</li>
<ul role="strong"></ul>
<input role="strong" type="checkbox">
<h1 role="strong">x</h1>
<a href="/a" role="strong">x</a>
<section aria-label="s" role="strong" onclick={f}>x</section>
<header role="strong">x</header>
<footer role="strong">x</footer>
<td role="strong" onclick={f}>x</td>
<th scope="row" role="strong">x</th>
<fieldset role="strong">x</fieldset>
<svelte:element this={tag} role="strong" onclick={f}>x</svelte:element>
