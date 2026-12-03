<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="list">x</div>
<div role="list" onclick={f} onkeydown={f}>x</div>
<span role="list" onclick={f}>x</span>
<div role="list" onmousedown={f} tabindex="0">x</div>
<div role="list" onclick={f} aria-disabled="true">x</div>
<button role="list">x</button>
<li role="list">x</li>
<ul role="list"></ul>
<input role="list" type="checkbox">
<h1 role="list">x</h1>
<a href="/a" role="list">x</a>
<section aria-label="s" role="list" onclick={f}>x</section>
<header role="list">x</header>
<footer role="list">x</footer>
<td role="list" onclick={f}>x</td>
<th scope="row" role="list">x</th>
<fieldset role="list">x</fieldset>
<svelte:element this={tag} role="list" onclick={f}>x</svelte:element>
