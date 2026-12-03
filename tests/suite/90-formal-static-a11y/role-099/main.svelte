<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="document">x</div>
<div role="document" onclick={f} onkeydown={f}>x</div>
<span role="document" onclick={f}>x</span>
<div role="document" onmousedown={f} tabindex="0">x</div>
<div role="document" onclick={f} aria-disabled="true">x</div>
<button role="document">x</button>
<li role="document">x</li>
<ul role="document"></ul>
<input role="document" type="checkbox">
<h1 role="document">x</h1>
<a href="/a" role="document">x</a>
<section aria-label="s" role="document" onclick={f}>x</section>
<header role="document">x</header>
<footer role="document">x</footer>
<td role="document" onclick={f}>x</td>
<th scope="row" role="document">x</th>
<fieldset role="document">x</fieldset>
<svelte:element this={tag} role="document" onclick={f}>x</svelte:element>
