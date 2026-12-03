<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="checkbox">x</div>
<div role="checkbox" onclick={f} onkeydown={f}>x</div>
<span role="checkbox" onclick={f}>x</span>
<div role="checkbox" onmousedown={f} tabindex="0">x</div>
<div role="checkbox" onclick={f} aria-disabled="true">x</div>
<button role="checkbox">x</button>
<li role="checkbox">x</li>
<ul role="checkbox"></ul>
<input role="checkbox" type="checkbox">
<h1 role="checkbox">x</h1>
<a href="/a" role="checkbox">x</a>
<section aria-label="s" role="checkbox" onclick={f}>x</section>
<header role="checkbox">x</header>
<footer role="checkbox">x</footer>
<td role="checkbox" onclick={f}>x</td>
<th scope="row" role="checkbox">x</th>
<fieldset role="checkbox">x</fieldset>
<svelte:element this={tag} role="checkbox" onclick={f}>x</svelte:element>
