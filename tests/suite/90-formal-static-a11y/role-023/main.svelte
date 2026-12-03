<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="grid">x</div>
<div role="grid" onclick={f} onkeydown={f}>x</div>
<span role="grid" onclick={f}>x</span>
<div role="grid" onmousedown={f} tabindex="0">x</div>
<div role="grid" onclick={f} aria-disabled="true">x</div>
<button role="grid">x</button>
<li role="grid">x</li>
<ul role="grid"></ul>
<input role="grid" type="checkbox">
<h1 role="grid">x</h1>
<a href="/a" role="grid">x</a>
<section aria-label="s" role="grid" onclick={f}>x</section>
<header role="grid">x</header>
<footer role="grid">x</footer>
<td role="grid" onclick={f}>x</td>
<th scope="row" role="grid">x</th>
<fieldset role="grid">x</fieldset>
<svelte:element this={tag} role="grid" onclick={f}>x</svelte:element>
