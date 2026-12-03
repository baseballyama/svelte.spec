<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="graphics-symbol">x</div>
<div role="graphics-symbol" onclick={f} onkeydown={f}>x</div>
<span role="graphics-symbol" onclick={f}>x</span>
<div role="graphics-symbol" onmousedown={f} tabindex="0">x</div>
<div role="graphics-symbol" onclick={f} aria-disabled="true">x</div>
<button role="graphics-symbol">x</button>
<li role="graphics-symbol">x</li>
<ul role="graphics-symbol"></ul>
<input role="graphics-symbol" type="checkbox">
<h1 role="graphics-symbol">x</h1>
<a href="/a" role="graphics-symbol">x</a>
<section aria-label="s" role="graphics-symbol" onclick={f}>x</section>
<header role="graphics-symbol">x</header>
<footer role="graphics-symbol">x</footer>
<td role="graphics-symbol" onclick={f}>x</td>
<th scope="row" role="graphics-symbol">x</th>
<fieldset role="graphics-symbol">x</fieldset>
<svelte:element this={tag} role="graphics-symbol" onclick={f}>x</svelte:element>
