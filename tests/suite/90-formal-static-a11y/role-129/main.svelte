<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="status">x</div>
<div role="status" onclick={f} onkeydown={f}>x</div>
<span role="status" onclick={f}>x</span>
<div role="status" onmousedown={f} tabindex="0">x</div>
<div role="status" onclick={f} aria-disabled="true">x</div>
<button role="status">x</button>
<li role="status">x</li>
<ul role="status"></ul>
<input role="status" type="checkbox">
<h1 role="status">x</h1>
<a href="/a" role="status">x</a>
<section aria-label="s" role="status" onclick={f}>x</section>
<header role="status">x</header>
<footer role="status">x</footer>
<td role="status" onclick={f}>x</td>
<th scope="row" role="status">x</th>
<fieldset role="status">x</fieldset>
<svelte:element this={tag} role="status" onclick={f}>x</svelte:element>
