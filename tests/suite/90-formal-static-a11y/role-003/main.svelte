<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="landmark">x</div>
<div role="landmark" onclick={f} onkeydown={f}>x</div>
<span role="landmark" onclick={f}>x</span>
<div role="landmark" onmousedown={f} tabindex="0">x</div>
<div role="landmark" onclick={f} aria-disabled="true">x</div>
<button role="landmark">x</button>
<li role="landmark">x</li>
<ul role="landmark"></ul>
<input role="landmark" type="checkbox">
<h1 role="landmark">x</h1>
<a href="/a" role="landmark">x</a>
<section aria-label="s" role="landmark" onclick={f}>x</section>
<header role="landmark">x</header>
<footer role="landmark">x</footer>
<td role="landmark" onclick={f}>x</td>
<th scope="row" role="landmark">x</th>
<fieldset role="landmark">x</fieldset>
<svelte:element this={tag} role="landmark" onclick={f}>x</svelte:element>
