<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="window">x</div>
<div role="window" onclick={f} onkeydown={f}>x</div>
<span role="window" onclick={f}>x</span>
<div role="window" onmousedown={f} tabindex="0">x</div>
<div role="window" onclick={f} aria-disabled="true">x</div>
<button role="window">x</button>
<li role="window">x</li>
<ul role="window"></ul>
<input role="window" type="checkbox">
<h1 role="window">x</h1>
<a href="/a" role="window">x</a>
<section aria-label="s" role="window" onclick={f}>x</section>
<header role="window">x</header>
<footer role="window">x</footer>
<td role="window" onclick={f}>x</td>
<th scope="row" role="window">x</th>
<fieldset role="window">x</fieldset>
<svelte:element this={tag} role="window" onclick={f}>x</svelte:element>
