<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-preface">x</div>
<div role="doc-preface" onclick={f} onkeydown={f}>x</div>
<span role="doc-preface" onclick={f}>x</span>
<div role="doc-preface" onmousedown={f} tabindex="0">x</div>
<div role="doc-preface" onclick={f} aria-disabled="true">x</div>
<button role="doc-preface">x</button>
<li role="doc-preface">x</li>
<ul role="doc-preface"></ul>
<input role="doc-preface" type="checkbox">
<h1 role="doc-preface">x</h1>
<a href="/a" role="doc-preface">x</a>
<section aria-label="s" role="doc-preface" onclick={f}>x</section>
<header role="doc-preface">x</header>
<footer role="doc-preface">x</footer>
<td role="doc-preface" onclick={f}>x</td>
<th scope="row" role="doc-preface">x</th>
<fieldset role="doc-preface">x</fieldset>
<svelte:element this={tag} role="doc-preface" onclick={f}>x</svelte:element>
