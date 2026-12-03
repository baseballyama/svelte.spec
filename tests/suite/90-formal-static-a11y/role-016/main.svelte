<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="columnheader">x</div>
<div role="columnheader" onclick={f} onkeydown={f}>x</div>
<span role="columnheader" onclick={f}>x</span>
<div role="columnheader" onmousedown={f} tabindex="0">x</div>
<div role="columnheader" onclick={f} aria-disabled="true">x</div>
<button role="columnheader">x</button>
<li role="columnheader">x</li>
<ul role="columnheader"></ul>
<input role="columnheader" type="checkbox">
<h1 role="columnheader">x</h1>
<a href="/a" role="columnheader">x</a>
<section aria-label="s" role="columnheader" onclick={f}>x</section>
<header role="columnheader">x</header>
<footer role="columnheader">x</footer>
<td role="columnheader" onclick={f}>x</td>
<th scope="row" role="columnheader">x</th>
<fieldset role="columnheader">x</fieldset>
<svelte:element this={tag} role="columnheader" onclick={f}>x</svelte:element>
