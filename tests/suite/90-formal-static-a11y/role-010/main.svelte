<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="widget">x</div>
<div role="widget" onclick={f} onkeydown={f}>x</div>
<span role="widget" onclick={f}>x</span>
<div role="widget" onmousedown={f} tabindex="0">x</div>
<div role="widget" onclick={f} aria-disabled="true">x</div>
<button role="widget">x</button>
<li role="widget">x</li>
<ul role="widget"></ul>
<input role="widget" type="checkbox">
<h1 role="widget">x</h1>
<a href="/a" role="widget">x</a>
<section aria-label="s" role="widget" onclick={f}>x</section>
<header role="widget">x</header>
<footer role="widget">x</footer>
<td role="widget" onclick={f}>x</td>
<th scope="row" role="widget">x</th>
<fieldset role="widget">x</fieldset>
<svelte:element this={tag} role="widget" onclick={f}>x</svelte:element>
