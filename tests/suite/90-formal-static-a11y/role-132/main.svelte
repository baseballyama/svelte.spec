<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="superscript">x</div>
<div role="superscript" onclick={f} onkeydown={f}>x</div>
<span role="superscript" onclick={f}>x</span>
<div role="superscript" onmousedown={f} tabindex="0">x</div>
<div role="superscript" onclick={f} aria-disabled="true">x</div>
<button role="superscript">x</button>
<li role="superscript">x</li>
<ul role="superscript"></ul>
<input role="superscript" type="checkbox">
<h1 role="superscript">x</h1>
<a href="/a" role="superscript">x</a>
<section aria-label="s" role="superscript" onclick={f}>x</section>
<header role="superscript">x</header>
<footer role="superscript">x</footer>
<td role="superscript" onclick={f}>x</td>
<th scope="row" role="superscript">x</th>
<fieldset role="superscript">x</fieldset>
<svelte:element this={tag} role="superscript" onclick={f}>x</svelte:element>
