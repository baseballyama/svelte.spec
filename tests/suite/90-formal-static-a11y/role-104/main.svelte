<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="graphics-document">x</div>
<div role="graphics-document" onclick={f} onkeydown={f}>x</div>
<span role="graphics-document" onclick={f}>x</span>
<div role="graphics-document" onmousedown={f} tabindex="0">x</div>
<div role="graphics-document" onclick={f} aria-disabled="true">x</div>
<button role="graphics-document">x</button>
<li role="graphics-document">x</li>
<ul role="graphics-document"></ul>
<input role="graphics-document" type="checkbox">
<h1 role="graphics-document">x</h1>
<a href="/a" role="graphics-document">x</a>
<section aria-label="s" role="graphics-document" onclick={f}>x</section>
<header role="graphics-document">x</header>
<footer role="graphics-document">x</footer>
<td role="graphics-document" onclick={f}>x</td>
<th scope="row" role="graphics-document">x</th>
<fieldset role="graphics-document">x</fieldset>
<svelte:element this={tag} role="graphics-document" onclick={f}>x</svelte:element>
