<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="row">x</div>
<div role="row" onclick={f} onkeydown={f}>x</div>
<span role="row" onclick={f}>x</span>
<div role="row" onmousedown={f} tabindex="0">x</div>
<div role="row" onclick={f} aria-disabled="true">x</div>
<button role="row">x</button>
<li role="row">x</li>
<ul role="row"></ul>
<input role="row" type="checkbox">
<h1 role="row">x</h1>
<a href="/a" role="row">x</a>
<section aria-label="s" role="row" onclick={f}>x</section>
<header role="row">x</header>
<footer role="row">x</footer>
<td role="row" onclick={f}>x</td>
<th scope="row" role="row">x</th>
<fieldset role="row">x</fieldset>
<svelte:element this={tag} role="row" onclick={f}>x</svelte:element>
