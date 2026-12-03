<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="meter">x</div>
<div role="meter" onclick={f} onkeydown={f}>x</div>
<span role="meter" onclick={f}>x</span>
<div role="meter" onmousedown={f} tabindex="0">x</div>
<div role="meter" onclick={f} aria-disabled="true">x</div>
<button role="meter">x</button>
<li role="meter">x</li>
<ul role="meter"></ul>
<input role="meter" type="checkbox">
<h1 role="meter">x</h1>
<a href="/a" role="meter">x</a>
<section aria-label="s" role="meter" onclick={f}>x</section>
<header role="meter">x</header>
<footer role="meter">x</footer>
<td role="meter" onclick={f}>x</td>
<th scope="row" role="meter">x</th>
<fieldset role="meter">x</fieldset>
<svelte:element this={tag} role="meter" onclick={f}>x</svelte:element>
