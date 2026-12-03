<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="region">x</div>
<div role="region" onclick={f} onkeydown={f}>x</div>
<span role="region" onclick={f}>x</span>
<div role="region" onmousedown={f} tabindex="0">x</div>
<div role="region" onclick={f} aria-disabled="true">x</div>
<button role="region">x</button>
<li role="region">x</li>
<ul role="region"></ul>
<input role="region" type="checkbox">
<h1 role="region">x</h1>
<a href="/a" role="region">x</a>
<section aria-label="s" role="region" onclick={f}>x</section>
<header role="region">x</header>
<footer role="region">x</footer>
<td role="region" onclick={f}>x</td>
<th scope="row" role="region">x</th>
<fieldset role="region">x</fieldset>
<svelte:element this={tag} role="region" onclick={f}>x</svelte:element>
