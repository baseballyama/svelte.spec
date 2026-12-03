<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="figure">x</div>
<div role="figure" onclick={f} onkeydown={f}>x</div>
<span role="figure" onclick={f}>x</span>
<div role="figure" onmousedown={f} tabindex="0">x</div>
<div role="figure" onclick={f} aria-disabled="true">x</div>
<button role="figure">x</button>
<li role="figure">x</li>
<ul role="figure"></ul>
<input role="figure" type="checkbox">
<h1 role="figure">x</h1>
<a href="/a" role="figure">x</a>
<section aria-label="s" role="figure" onclick={f}>x</section>
<header role="figure">x</header>
<footer role="figure">x</footer>
<td role="figure" onclick={f}>x</td>
<th scope="row" role="figure">x</th>
<fieldset role="figure">x</fieldset>
<svelte:element this={tag} role="figure" onclick={f}>x</svelte:element>
