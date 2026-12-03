<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="bogus">x</div>
<div role="bogus" onclick={f} onkeydown={f}>x</div>
<span role="bogus" onclick={f}>x</span>
<div role="bogus" onmousedown={f} tabindex="0">x</div>
<div role="bogus" onclick={f} aria-disabled="true">x</div>
<button role="bogus">x</button>
<li role="bogus">x</li>
<ul role="bogus"></ul>
<input role="bogus" type="checkbox">
<h1 role="bogus">x</h1>
<a href="/a" role="bogus">x</a>
<section aria-label="s" role="bogus" onclick={f}>x</section>
<header role="bogus">x</header>
<footer role="bogus">x</footer>
<td role="bogus" onclick={f}>x</td>
<th scope="row" role="bogus">x</th>
<fieldset role="bogus">x</fieldset>
<svelte:element this={tag} role="bogus" onclick={f}>x</svelte:element>
