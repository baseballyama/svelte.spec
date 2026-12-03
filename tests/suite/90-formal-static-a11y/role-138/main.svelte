<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="generic">x</div>
<div role="generic" onclick={f} onkeydown={f}>x</div>
<span role="generic" onclick={f}>x</span>
<div role="generic" onmousedown={f} tabindex="0">x</div>
<div role="generic" onclick={f} aria-disabled="true">x</div>
<button role="generic">x</button>
<li role="generic">x</li>
<ul role="generic"></ul>
<input role="generic" type="checkbox">
<h1 role="generic">x</h1>
<a href="/a" role="generic">x</a>
<section aria-label="s" role="generic" onclick={f}>x</section>
<header role="generic">x</header>
<footer role="generic">x</footer>
<td role="generic" onclick={f}>x</td>
<th scope="row" role="generic">x</th>
<fieldset role="generic">x</fieldset>
<svelte:element this={tag} role="generic" onclick={f}>x</svelte:element>
