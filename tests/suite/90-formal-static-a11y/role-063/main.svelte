<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-acknowledgments">x</div>
<div role="doc-acknowledgments" onclick={f} onkeydown={f}>x</div>
<span role="doc-acknowledgments" onclick={f}>x</span>
<div role="doc-acknowledgments" onmousedown={f} tabindex="0">x</div>
<div role="doc-acknowledgments" onclick={f} aria-disabled="true">x</div>
<button role="doc-acknowledgments">x</button>
<li role="doc-acknowledgments">x</li>
<ul role="doc-acknowledgments"></ul>
<input role="doc-acknowledgments" type="checkbox">
<h1 role="doc-acknowledgments">x</h1>
<a href="/a" role="doc-acknowledgments">x</a>
<section aria-label="s" role="doc-acknowledgments" onclick={f}>x</section>
<header role="doc-acknowledgments">x</header>
<footer role="doc-acknowledgments">x</footer>
<td role="doc-acknowledgments" onclick={f}>x</td>
<th scope="row" role="doc-acknowledgments">x</th>
<fieldset role="doc-acknowledgments">x</fieldset>
<svelte:element this={tag} role="doc-acknowledgments" onclick={f}>x</svelte:element>
