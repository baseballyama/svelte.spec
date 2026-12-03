<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="treeitem">x</div>
<div role="treeitem" onclick={f} onkeydown={f}>x</div>
<span role="treeitem" onclick={f}>x</span>
<div role="treeitem" onmousedown={f} tabindex="0">x</div>
<div role="treeitem" onclick={f} aria-disabled="true">x</div>
<button role="treeitem">x</button>
<li role="treeitem">x</li>
<ul role="treeitem"></ul>
<input role="treeitem" type="checkbox">
<h1 role="treeitem">x</h1>
<a href="/a" role="treeitem">x</a>
<section aria-label="s" role="treeitem" onclick={f}>x</section>
<header role="treeitem">x</header>
<footer role="treeitem">x</footer>
<td role="treeitem" onclick={f}>x</td>
<th scope="row" role="treeitem">x</th>
<fieldset role="treeitem">x</fieldset>
<svelte:element this={tag} role="treeitem" onclick={f}>x</svelte:element>
