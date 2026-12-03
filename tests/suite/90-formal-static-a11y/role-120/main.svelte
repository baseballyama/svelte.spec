<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="none">x</div>
<div role="none" onclick={f} onkeydown={f}>x</div>
<span role="none" onclick={f}>x</span>
<div role="none" onmousedown={f} tabindex="0">x</div>
<div role="none" onclick={f} aria-disabled="true">x</div>
<button role="none">x</button>
<li role="none">x</li>
<ul role="none"></ul>
<input role="none" type="checkbox">
<h1 role="none">x</h1>
<a href="/a" role="none">x</a>
<section aria-label="s" role="none" onclick={f}>x</section>
<header role="none">x</header>
<footer role="none">x</footer>
<td role="none" onclick={f}>x</td>
<th scope="row" role="none">x</th>
<fieldset role="none">x</fieldset>
<svelte:element this={tag} role="none" onclick={f}>x</svelte:element>
