<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-colophon">x</div>
<div role="doc-colophon" onclick={f} onkeydown={f}>x</div>
<span role="doc-colophon" onclick={f}>x</span>
<div role="doc-colophon" onmousedown={f} tabindex="0">x</div>
<div role="doc-colophon" onclick={f} aria-disabled="true">x</div>
<button role="doc-colophon">x</button>
<li role="doc-colophon">x</li>
<ul role="doc-colophon"></ul>
<input role="doc-colophon" type="checkbox">
<h1 role="doc-colophon">x</h1>
<a href="/a" role="doc-colophon">x</a>
<section aria-label="s" role="doc-colophon" onclick={f}>x</section>
<header role="doc-colophon">x</header>
<footer role="doc-colophon">x</footer>
<td role="doc-colophon" onclick={f}>x</td>
<th scope="row" role="doc-colophon">x</th>
<fieldset role="doc-colophon">x</fieldset>
<svelte:element this={tag} role="doc-colophon" onclick={f}>x</svelte:element>
