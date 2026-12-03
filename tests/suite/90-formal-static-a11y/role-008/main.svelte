<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="select">x</div>
<div role="select" onclick={f} onkeydown={f}>x</div>
<span role="select" onclick={f}>x</span>
<div role="select" onmousedown={f} tabindex="0">x</div>
<div role="select" onclick={f} aria-disabled="true">x</div>
<button role="select">x</button>
<li role="select">x</li>
<ul role="select"></ul>
<input role="select" type="checkbox">
<h1 role="select">x</h1>
<a href="/a" role="select">x</a>
<section aria-label="s" role="select" onclick={f}>x</section>
<header role="select">x</header>
<footer role="select">x</footer>
<td role="select" onclick={f}>x</td>
<th scope="row" role="select">x</th>
<fieldset role="select">x</fieldset>
<svelte:element this={tag} role="select" onclick={f}>x</svelte:element>
