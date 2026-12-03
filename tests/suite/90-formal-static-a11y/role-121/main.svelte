<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="note">x</div>
<div role="note" onclick={f} onkeydown={f}>x</div>
<span role="note" onclick={f}>x</span>
<div role="note" onmousedown={f} tabindex="0">x</div>
<div role="note" onclick={f} aria-disabled="true">x</div>
<button role="note">x</button>
<li role="note">x</li>
<ul role="note"></ul>
<input role="note" type="checkbox">
<h1 role="note">x</h1>
<a href="/a" role="note">x</a>
<section aria-label="s" role="note" onclick={f}>x</section>
<header role="note">x</header>
<footer role="note">x</footer>
<td role="note" onclick={f}>x</td>
<th scope="row" role="note">x</th>
<fieldset role="note">x</fieldset>
<svelte:element this={tag} role="note" onclick={f}>x</svelte:element>
