<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="main">x</div>
<div role="main" onclick={f} onkeydown={f}>x</div>
<span role="main" onclick={f}>x</span>
<div role="main" onmousedown={f} tabindex="0">x</div>
<div role="main" onclick={f} aria-disabled="true">x</div>
<button role="main">x</button>
<li role="main">x</li>
<ul role="main"></ul>
<input role="main" type="checkbox">
<h1 role="main">x</h1>
<a href="/a" role="main">x</a>
<section aria-label="s" role="main" onclick={f}>x</section>
<header role="main">x</header>
<footer role="main">x</footer>
<td role="main" onclick={f}>x</td>
<th scope="row" role="main">x</th>
<fieldset role="main">x</fieldset>
<svelte:element this={tag} role="main" onclick={f}>x</svelte:element>
