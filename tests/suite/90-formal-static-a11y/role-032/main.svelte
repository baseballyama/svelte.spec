<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="option">x</div>
<div role="option" onclick={f} onkeydown={f}>x</div>
<span role="option" onclick={f}>x</span>
<div role="option" onmousedown={f} tabindex="0">x</div>
<div role="option" onclick={f} aria-disabled="true">x</div>
<button role="option">x</button>
<li role="option">x</li>
<ul role="option"></ul>
<input role="option" type="checkbox">
<h1 role="option">x</h1>
<a href="/a" role="option">x</a>
<section aria-label="s" role="option" onclick={f}>x</section>
<header role="option">x</header>
<footer role="option">x</footer>
<td role="option" onclick={f}>x</td>
<th scope="row" role="option">x</th>
<fieldset role="option">x</fieldset>
<svelte:element this={tag} role="option" onclick={f}>x</svelte:element>
