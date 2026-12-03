<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="img">x</div>
<div role="img" onclick={f} onkeydown={f}>x</div>
<span role="img" onclick={f}>x</span>
<div role="img" onmousedown={f} tabindex="0">x</div>
<div role="img" onclick={f} aria-disabled="true">x</div>
<button role="img">x</button>
<li role="img">x</li>
<ul role="img"></ul>
<input role="img" type="checkbox">
<h1 role="img">x</h1>
<a href="/a" role="img">x</a>
<section aria-label="s" role="img" onclick={f}>x</section>
<header role="img">x</header>
<footer role="img">x</footer>
<td role="img" onclick={f}>x</td>
<th scope="row" role="img">x</th>
<fieldset role="img">x</fieldset>
<svelte:element this={tag} role="img" onclick={f}>x</svelte:element>
