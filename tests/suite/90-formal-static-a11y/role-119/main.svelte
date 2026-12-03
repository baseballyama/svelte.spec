<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="navigation">x</div>
<div role="navigation" onclick={f} onkeydown={f}>x</div>
<span role="navigation" onclick={f}>x</span>
<div role="navigation" onmousedown={f} tabindex="0">x</div>
<div role="navigation" onclick={f} aria-disabled="true">x</div>
<button role="navigation">x</button>
<li role="navigation">x</li>
<ul role="navigation"></ul>
<input role="navigation" type="checkbox">
<h1 role="navigation">x</h1>
<a href="/a" role="navigation">x</a>
<section aria-label="s" role="navigation" onclick={f}>x</section>
<header role="navigation">x</header>
<footer role="navigation">x</footer>
<td role="navigation" onclick={f}>x</td>
<th scope="row" role="navigation">x</th>
<fieldset role="navigation">x</fieldset>
<svelte:element this={tag} role="navigation" onclick={f}>x</svelte:element>
