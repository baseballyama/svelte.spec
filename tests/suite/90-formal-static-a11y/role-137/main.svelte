<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="tooltip">x</div>
<div role="tooltip" onclick={f} onkeydown={f}>x</div>
<span role="tooltip" onclick={f}>x</span>
<div role="tooltip" onmousedown={f} tabindex="0">x</div>
<div role="tooltip" onclick={f} aria-disabled="true">x</div>
<button role="tooltip">x</button>
<li role="tooltip">x</li>
<ul role="tooltip"></ul>
<input role="tooltip" type="checkbox">
<h1 role="tooltip">x</h1>
<a href="/a" role="tooltip">x</a>
<section aria-label="s" role="tooltip" onclick={f}>x</section>
<header role="tooltip">x</header>
<footer role="tooltip">x</footer>
<td role="tooltip" onclick={f}>x</td>
<th scope="row" role="tooltip">x</th>
<fieldset role="tooltip">x</fieldset>
<svelte:element this={tag} role="tooltip" onclick={f}>x</svelte:element>
