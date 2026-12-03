<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="section">x</div>
<div role="section" onclick={f} onkeydown={f}>x</div>
<span role="section" onclick={f}>x</span>
<div role="section" onmousedown={f} tabindex="0">x</div>
<div role="section" onclick={f} aria-disabled="true">x</div>
<button role="section">x</button>
<li role="section">x</li>
<ul role="section"></ul>
<input role="section" type="checkbox">
<h1 role="section">x</h1>
<a href="/a" role="section">x</a>
<section aria-label="s" role="section" onclick={f}>x</section>
<header role="section">x</header>
<footer role="section">x</footer>
<td role="section" onclick={f}>x</td>
<th scope="row" role="section">x</th>
<fieldset role="section">x</fieldset>
<svelte:element this={tag} role="section" onclick={f}>x</svelte:element>
