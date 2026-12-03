<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="tree">x</div>
<div role="tree" onclick={f} onkeydown={f}>x</div>
<span role="tree" onclick={f}>x</span>
<div role="tree" onmousedown={f} tabindex="0">x</div>
<div role="tree" onclick={f} aria-disabled="true">x</div>
<button role="tree">x</button>
<li role="tree">x</li>
<ul role="tree"></ul>
<input role="tree" type="checkbox">
<h1 role="tree">x</h1>
<a href="/a" role="tree">x</a>
<section aria-label="s" role="tree" onclick={f}>x</section>
<header role="tree">x</header>
<footer role="tree">x</footer>
<td role="tree" onclick={f}>x</td>
<th scope="row" role="tree">x</th>
<fieldset role="tree">x</fieldset>
<svelte:element this={tag} role="tree" onclick={f}>x</svelte:element>
