<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="term">x</div>
<div role="term" onclick={f} onkeydown={f}>x</div>
<span role="term" onclick={f}>x</span>
<div role="term" onmousedown={f} tabindex="0">x</div>
<div role="term" onclick={f} aria-disabled="true">x</div>
<button role="term">x</button>
<li role="term">x</li>
<ul role="term"></ul>
<input role="term" type="checkbox">
<h1 role="term">x</h1>
<a href="/a" role="term">x</a>
<section aria-label="s" role="term" onclick={f}>x</section>
<header role="term">x</header>
<footer role="term">x</footer>
<td role="term" onclick={f}>x</td>
<th scope="row" role="term">x</th>
<fieldset role="term">x</fieldset>
<svelte:element this={tag} role="term" onclick={f}>x</svelte:element>
