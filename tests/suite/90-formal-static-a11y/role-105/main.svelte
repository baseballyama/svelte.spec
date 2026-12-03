<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="graphics-object">x</div>
<div role="graphics-object" onclick={f} onkeydown={f}>x</div>
<span role="graphics-object" onclick={f}>x</span>
<div role="graphics-object" onmousedown={f} tabindex="0">x</div>
<div role="graphics-object" onclick={f} aria-disabled="true">x</div>
<button role="graphics-object">x</button>
<li role="graphics-object">x</li>
<ul role="graphics-object"></ul>
<input role="graphics-object" type="checkbox">
<h1 role="graphics-object">x</h1>
<a href="/a" role="graphics-object">x</a>
<section aria-label="s" role="graphics-object" onclick={f}>x</section>
<header role="graphics-object">x</header>
<footer role="graphics-object">x</footer>
<td role="graphics-object" onclick={f}>x</td>
<th scope="row" role="graphics-object">x</th>
<fieldset role="graphics-object">x</fieldset>
<svelte:element this={tag} role="graphics-object" onclick={f}>x</svelte:element>
