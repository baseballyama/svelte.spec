<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="definition">x</div>
<div role="definition" onclick={f} onkeydown={f}>x</div>
<span role="definition" onclick={f}>x</span>
<div role="definition" onmousedown={f} tabindex="0">x</div>
<div role="definition" onclick={f} aria-disabled="true">x</div>
<button role="definition">x</button>
<li role="definition">x</li>
<ul role="definition"></ul>
<input role="definition" type="checkbox">
<h1 role="definition">x</h1>
<a href="/a" role="definition">x</a>
<section aria-label="s" role="definition" onclick={f}>x</section>
<header role="definition">x</header>
<footer role="definition">x</footer>
<td role="definition" onclick={f}>x</td>
<th scope="row" role="definition">x</th>
<fieldset role="definition">x</fieldset>
<svelte:element this={tag} role="definition" onclick={f}>x</svelte:element>
