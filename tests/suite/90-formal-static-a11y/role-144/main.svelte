<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="WIDGET">x</div>
<div role="WIDGET" onclick={f} onkeydown={f}>x</div>
<span role="WIDGET" onclick={f}>x</span>
<div role="WIDGET" onmousedown={f} tabindex="0">x</div>
<div role="WIDGET" onclick={f} aria-disabled="true">x</div>
<button role="WIDGET">x</button>
<li role="WIDGET">x</li>
<ul role="WIDGET"></ul>
<input role="WIDGET" type="checkbox">
<h1 role="WIDGET">x</h1>
<a href="/a" role="WIDGET">x</a>
<section aria-label="s" role="WIDGET" onclick={f}>x</section>
<header role="WIDGET">x</header>
<footer role="WIDGET">x</footer>
<td role="WIDGET" onclick={f}>x</td>
<th scope="row" role="WIDGET">x</th>
<fieldset role="WIDGET">x</fieldset>
<svelte:element this={tag} role="WIDGET" onclick={f}>x</svelte:element>
