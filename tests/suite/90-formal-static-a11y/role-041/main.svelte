<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="switch">x</div>
<div role="switch" onclick={f} onkeydown={f}>x</div>
<span role="switch" onclick={f}>x</span>
<div role="switch" onmousedown={f} tabindex="0">x</div>
<div role="switch" onclick={f} aria-disabled="true">x</div>
<button role="switch">x</button>
<li role="switch">x</li>
<ul role="switch"></ul>
<input role="switch" type="checkbox">
<h1 role="switch">x</h1>
<a href="/a" role="switch">x</a>
<section aria-label="s" role="switch" onclick={f}>x</section>
<header role="switch">x</header>
<footer role="switch">x</footer>
<td role="switch" onclick={f}>x</td>
<th scope="row" role="switch">x</th>
<fieldset role="switch">x</fieldset>
<svelte:element this={tag} role="switch" onclick={f}>x</svelte:element>
