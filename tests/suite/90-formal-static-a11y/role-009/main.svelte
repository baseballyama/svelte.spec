<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="structure">x</div>
<div role="structure" onclick={f} onkeydown={f}>x</div>
<span role="structure" onclick={f}>x</span>
<div role="structure" onmousedown={f} tabindex="0">x</div>
<div role="structure" onclick={f} aria-disabled="true">x</div>
<button role="structure">x</button>
<li role="structure">x</li>
<ul role="structure"></ul>
<input role="structure" type="checkbox">
<h1 role="structure">x</h1>
<a href="/a" role="structure">x</a>
<section aria-label="s" role="structure" onclick={f}>x</section>
<header role="structure">x</header>
<footer role="structure">x</footer>
<td role="structure" onclick={f}>x</td>
<th scope="row" role="structure">x</th>
<fieldset role="structure">x</fieldset>
<svelte:element this={tag} role="structure" onclick={f}>x</svelte:element>
