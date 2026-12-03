<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-pagefooter">x</div>
<div role="doc-pagefooter" onclick={f} onkeydown={f}>x</div>
<span role="doc-pagefooter" onclick={f}>x</span>
<div role="doc-pagefooter" onmousedown={f} tabindex="0">x</div>
<div role="doc-pagefooter" onclick={f} aria-disabled="true">x</div>
<button role="doc-pagefooter">x</button>
<li role="doc-pagefooter">x</li>
<ul role="doc-pagefooter"></ul>
<input role="doc-pagefooter" type="checkbox">
<h1 role="doc-pagefooter">x</h1>
<a href="/a" role="doc-pagefooter">x</a>
<section aria-label="s" role="doc-pagefooter" onclick={f}>x</section>
<header role="doc-pagefooter">x</header>
<footer role="doc-pagefooter">x</footer>
<td role="doc-pagefooter" onclick={f}>x</td>
<th scope="row" role="doc-pagefooter">x</th>
<fieldset role="doc-pagefooter">x</fieldset>
<svelte:element this={tag} role="doc-pagefooter" onclick={f}>x</svelte:element>
