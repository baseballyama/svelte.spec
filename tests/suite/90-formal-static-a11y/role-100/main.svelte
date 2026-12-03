<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="emphasis">x</div>
<div role="emphasis" onclick={f} onkeydown={f}>x</div>
<span role="emphasis" onclick={f}>x</span>
<div role="emphasis" onmousedown={f} tabindex="0">x</div>
<div role="emphasis" onclick={f} aria-disabled="true">x</div>
<button role="emphasis">x</button>
<li role="emphasis">x</li>
<ul role="emphasis"></ul>
<input role="emphasis" type="checkbox">
<h1 role="emphasis">x</h1>
<a href="/a" role="emphasis">x</a>
<section aria-label="s" role="emphasis" onclick={f}>x</section>
<header role="emphasis">x</header>
<footer role="emphasis">x</footer>
<td role="emphasis" onclick={f}>x</td>
<th scope="row" role="emphasis">x</th>
<fieldset role="emphasis">x</fieldset>
<svelte:element this={tag} role="emphasis" onclick={f}>x</svelte:element>
