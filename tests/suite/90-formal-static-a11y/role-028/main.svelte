<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="menubar">x</div>
<div role="menubar" onclick={f} onkeydown={f}>x</div>
<span role="menubar" onclick={f}>x</span>
<div role="menubar" onmousedown={f} tabindex="0">x</div>
<div role="menubar" onclick={f} aria-disabled="true">x</div>
<button role="menubar">x</button>
<li role="menubar">x</li>
<ul role="menubar"></ul>
<input role="menubar" type="checkbox">
<h1 role="menubar">x</h1>
<a href="/a" role="menubar">x</a>
<section aria-label="s" role="menubar" onclick={f}>x</section>
<header role="menubar">x</header>
<footer role="menubar">x</footer>
<td role="menubar" onclick={f}>x</td>
<th scope="row" role="menubar">x</th>
<fieldset role="menubar">x</fieldset>
<svelte:element this={tag} role="menubar" onclick={f}>x</svelte:element>
