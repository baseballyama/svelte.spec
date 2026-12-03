<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="bogus widget">x</div>
<div role="bogus widget" onclick={f} onkeydown={f}>x</div>
<span role="bogus widget" onclick={f}>x</span>
<div role="bogus widget" onmousedown={f} tabindex="0">x</div>
<div role="bogus widget" onclick={f} aria-disabled="true">x</div>
<button role="bogus widget">x</button>
<li role="bogus widget">x</li>
<ul role="bogus widget"></ul>
<input role="bogus widget" type="checkbox">
<h1 role="bogus widget">x</h1>
<a href="/a" role="bogus widget">x</a>
<section aria-label="s" role="bogus widget" onclick={f}>x</section>
<header role="bogus widget">x</header>
<footer role="bogus widget">x</footer>
<td role="bogus widget" onclick={f}>x</td>
<th scope="row" role="bogus widget">x</th>
<fieldset role="bogus widget">x</fieldset>
<svelte:element this={tag} role="bogus widget" onclick={f}>x</svelte:element>
