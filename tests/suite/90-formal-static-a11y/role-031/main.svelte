<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="menuitemradio">x</div>
<div role="menuitemradio" onclick={f} onkeydown={f}>x</div>
<span role="menuitemradio" onclick={f}>x</span>
<div role="menuitemradio" onmousedown={f} tabindex="0">x</div>
<div role="menuitemradio" onclick={f} aria-disabled="true">x</div>
<button role="menuitemradio">x</button>
<li role="menuitemradio">x</li>
<ul role="menuitemradio"></ul>
<input role="menuitemradio" type="checkbox">
<h1 role="menuitemradio">x</h1>
<a href="/a" role="menuitemradio">x</a>
<section aria-label="s" role="menuitemradio" onclick={f}>x</section>
<header role="menuitemradio">x</header>
<footer role="menuitemradio">x</footer>
<td role="menuitemradio" onclick={f}>x</td>
<th scope="row" role="menuitemradio">x</th>
<fieldset role="menuitemradio">x</fieldset>
<svelte:element this={tag} role="menuitemradio" onclick={f}>x</svelte:element>
