<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="banner">x</div>
<div role="banner" onclick={f} onkeydown={f}>x</div>
<span role="banner" onclick={f}>x</span>
<div role="banner" onmousedown={f} tabindex="0">x</div>
<div role="banner" onclick={f} aria-disabled="true">x</div>
<button role="banner">x</button>
<li role="banner">x</li>
<ul role="banner"></ul>
<input role="banner" type="checkbox">
<h1 role="banner">x</h1>
<a href="/a" role="banner">x</a>
<section aria-label="s" role="banner" onclick={f}>x</section>
<header role="banner">x</header>
<footer role="banner">x</footer>
<td role="banner" onclick={f}>x</td>
<th scope="row" role="banner">x</th>
<fieldset role="banner">x</fieldset>
<svelte:element this={tag} role="banner" onclick={f}>x</svelte:element>
