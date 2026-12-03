<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="treegrid">x</div>
<div role="treegrid" onclick={f} onkeydown={f}>x</div>
<span role="treegrid" onclick={f}>x</span>
<div role="treegrid" onmousedown={f} tabindex="0">x</div>
<div role="treegrid" onclick={f} aria-disabled="true">x</div>
<button role="treegrid">x</button>
<li role="treegrid">x</li>
<ul role="treegrid"></ul>
<input role="treegrid" type="checkbox">
<h1 role="treegrid">x</h1>
<a href="/a" role="treegrid">x</a>
<section aria-label="s" role="treegrid" onclick={f}>x</section>
<header role="treegrid">x</header>
<footer role="treegrid">x</footer>
<td role="treegrid" onclick={f}>x</td>
<th scope="row" role="treegrid">x</th>
<fieldset role="treegrid">x</fieldset>
<svelte:element this={tag} role="treegrid" onclick={f}>x</svelte:element>
