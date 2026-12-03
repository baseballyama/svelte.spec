<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-afterword">x</div>
<div role="doc-afterword" onclick={f} onkeydown={f}>x</div>
<span role="doc-afterword" onclick={f}>x</span>
<div role="doc-afterword" onmousedown={f} tabindex="0">x</div>
<div role="doc-afterword" onclick={f} aria-disabled="true">x</div>
<button role="doc-afterword">x</button>
<li role="doc-afterword">x</li>
<ul role="doc-afterword"></ul>
<input role="doc-afterword" type="checkbox">
<h1 role="doc-afterword">x</h1>
<a href="/a" role="doc-afterword">x</a>
<section aria-label="s" role="doc-afterword" onclick={f}>x</section>
<header role="doc-afterword">x</header>
<footer role="doc-afterword">x</footer>
<td role="doc-afterword" onclick={f}>x</td>
<th scope="row" role="doc-afterword">x</th>
<fieldset role="doc-afterword">x</fieldset>
<svelte:element this={tag} role="doc-afterword" onclick={f}>x</svelte:element>
