<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="menuitem">x</div>
<div role="menuitem" onclick={f} onkeydown={f}>x</div>
<span role="menuitem" onclick={f}>x</span>
<div role="menuitem" onmousedown={f} tabindex="0">x</div>
<div role="menuitem" onclick={f} aria-disabled="true">x</div>
<button role="menuitem">x</button>
<li role="menuitem">x</li>
<ul role="menuitem"></ul>
<input role="menuitem" type="checkbox">
<h1 role="menuitem">x</h1>
<a href="/a" role="menuitem">x</a>
<section aria-label="s" role="menuitem" onclick={f}>x</section>
<header role="menuitem">x</header>
<footer role="menuitem">x</footer>
<td role="menuitem" onclick={f}>x</td>
<th scope="row" role="menuitem">x</th>
<fieldset role="menuitem">x</fieldset>
<svelte:element this={tag} role="menuitem" onclick={f}>x</svelte:element>
