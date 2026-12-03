<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-dedication">x</div>
<div role="doc-dedication" onclick={f} onkeydown={f}>x</div>
<span role="doc-dedication" onclick={f}>x</span>
<div role="doc-dedication" onmousedown={f} tabindex="0">x</div>
<div role="doc-dedication" onclick={f} aria-disabled="true">x</div>
<button role="doc-dedication">x</button>
<li role="doc-dedication">x</li>
<ul role="doc-dedication"></ul>
<input role="doc-dedication" type="checkbox">
<h1 role="doc-dedication">x</h1>
<a href="/a" role="doc-dedication">x</a>
<section aria-label="s" role="doc-dedication" onclick={f}>x</section>
<header role="doc-dedication">x</header>
<footer role="doc-dedication">x</footer>
<td role="doc-dedication" onclick={f}>x</td>
<th scope="row" role="doc-dedication">x</th>
<fieldset role="doc-dedication">x</fieldset>
<svelte:element this={tag} role="doc-dedication" onclick={f}>x</svelte:element>
