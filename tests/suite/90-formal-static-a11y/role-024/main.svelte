<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="gridcell">x</div>
<div role="gridcell" onclick={f} onkeydown={f}>x</div>
<span role="gridcell" onclick={f}>x</span>
<div role="gridcell" onmousedown={f} tabindex="0">x</div>
<div role="gridcell" onclick={f} aria-disabled="true">x</div>
<button role="gridcell">x</button>
<li role="gridcell">x</li>
<ul role="gridcell"></ul>
<input role="gridcell" type="checkbox">
<h1 role="gridcell">x</h1>
<a href="/a" role="gridcell">x</a>
<section aria-label="s" role="gridcell" onclick={f}>x</section>
<header role="gridcell">x</header>
<footer role="gridcell">x</footer>
<td role="gridcell" onclick={f}>x</td>
<th scope="row" role="gridcell">x</th>
<fieldset role="gridcell">x</fieldset>
<svelte:element this={tag} role="gridcell" onclick={f}>x</svelte:element>
