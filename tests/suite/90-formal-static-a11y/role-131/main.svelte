<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="subscript">x</div>
<div role="subscript" onclick={f} onkeydown={f}>x</div>
<span role="subscript" onclick={f}>x</span>
<div role="subscript" onmousedown={f} tabindex="0">x</div>
<div role="subscript" onclick={f} aria-disabled="true">x</div>
<button role="subscript">x</button>
<li role="subscript">x</li>
<ul role="subscript"></ul>
<input role="subscript" type="checkbox">
<h1 role="subscript">x</h1>
<a href="/a" role="subscript">x</a>
<section aria-label="s" role="subscript" onclick={f}>x</section>
<header role="subscript">x</header>
<footer role="subscript">x</footer>
<td role="subscript" onclick={f}>x</td>
<th scope="row" role="subscript">x</th>
<fieldset role="subscript">x</fieldset>
<svelte:element this={tag} role="subscript" onclick={f}>x</svelte:element>
