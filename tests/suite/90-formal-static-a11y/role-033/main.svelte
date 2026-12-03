<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="radio">x</div>
<div role="radio" onclick={f} onkeydown={f}>x</div>
<span role="radio" onclick={f}>x</span>
<div role="radio" onmousedown={f} tabindex="0">x</div>
<div role="radio" onclick={f} aria-disabled="true">x</div>
<button role="radio">x</button>
<li role="radio">x</li>
<ul role="radio"></ul>
<input role="radio" type="checkbox">
<h1 role="radio">x</h1>
<a href="/a" role="radio">x</a>
<section aria-label="s" role="radio" onclick={f}>x</section>
<header role="radio">x</header>
<footer role="radio">x</footer>
<td role="radio" onclick={f}>x</td>
<th scope="row" role="radio">x</th>
<fieldset role="radio">x</fieldset>
<svelte:element this={tag} role="radio" onclick={f}>x</svelte:element>
