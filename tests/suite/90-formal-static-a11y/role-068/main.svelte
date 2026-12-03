<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-chapter">x</div>
<div role="doc-chapter" onclick={f} onkeydown={f}>x</div>
<span role="doc-chapter" onclick={f}>x</span>
<div role="doc-chapter" onmousedown={f} tabindex="0">x</div>
<div role="doc-chapter" onclick={f} aria-disabled="true">x</div>
<button role="doc-chapter">x</button>
<li role="doc-chapter">x</li>
<ul role="doc-chapter"></ul>
<input role="doc-chapter" type="checkbox">
<h1 role="doc-chapter">x</h1>
<a href="/a" role="doc-chapter">x</a>
<section aria-label="s" role="doc-chapter" onclick={f}>x</section>
<header role="doc-chapter">x</header>
<footer role="doc-chapter">x</footer>
<td role="doc-chapter" onclick={f}>x</td>
<th scope="row" role="doc-chapter">x</th>
<fieldset role="doc-chapter">x</fieldset>
<svelte:element this={tag} role="doc-chapter" onclick={f}>x</svelte:element>
