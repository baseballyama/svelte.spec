<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="group">x</div>
<div role="group" onclick={f} onkeydown={f}>x</div>
<span role="group" onclick={f}>x</span>
<div role="group" onmousedown={f} tabindex="0">x</div>
<div role="group" onclick={f} aria-disabled="true">x</div>
<button role="group">x</button>
<li role="group">x</li>
<ul role="group"></ul>
<input role="group" type="checkbox">
<h1 role="group">x</h1>
<a href="/a" role="group">x</a>
<section aria-label="s" role="group" onclick={f}>x</section>
<header role="group">x</header>
<footer role="group">x</footer>
<td role="group" onclick={f}>x</td>
<th scope="row" role="group">x</th>
<fieldset role="group">x</fieldset>
<svelte:element this={tag} role="group" onclick={f}>x</svelte:element>
