<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-epilogue">x</div>
<div role="doc-epilogue" onclick={f} onkeydown={f}>x</div>
<span role="doc-epilogue" onclick={f}>x</span>
<div role="doc-epilogue" onmousedown={f} tabindex="0">x</div>
<div role="doc-epilogue" onclick={f} aria-disabled="true">x</div>
<button role="doc-epilogue">x</button>
<li role="doc-epilogue">x</li>
<ul role="doc-epilogue"></ul>
<input role="doc-epilogue" type="checkbox">
<h1 role="doc-epilogue">x</h1>
<a href="/a" role="doc-epilogue">x</a>
<section aria-label="s" role="doc-epilogue" onclick={f}>x</section>
<header role="doc-epilogue">x</header>
<footer role="doc-epilogue">x</footer>
<td role="doc-epilogue" onclick={f}>x</td>
<th scope="row" role="doc-epilogue">x</th>
<fieldset role="doc-epilogue">x</fieldset>
<svelte:element this={tag} role="doc-epilogue" onclick={f}>x</svelte:element>
