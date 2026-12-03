<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="roletype">x</div>
<div role="roletype" onclick={f} onkeydown={f}>x</div>
<span role="roletype" onclick={f}>x</span>
<div role="roletype" onmousedown={f} tabindex="0">x</div>
<div role="roletype" onclick={f} aria-disabled="true">x</div>
<button role="roletype">x</button>
<li role="roletype">x</li>
<ul role="roletype"></ul>
<input role="roletype" type="checkbox">
<h1 role="roletype">x</h1>
<a href="/a" role="roletype">x</a>
<section aria-label="s" role="roletype" onclick={f}>x</section>
<header role="roletype">x</header>
<footer role="roletype">x</footer>
<td role="roletype" onclick={f}>x</td>
<th scope="row" role="roletype">x</th>
<fieldset role="roletype">x</fieldset>
<svelte:element this={tag} role="roletype" onclick={f}>x</svelte:element>
