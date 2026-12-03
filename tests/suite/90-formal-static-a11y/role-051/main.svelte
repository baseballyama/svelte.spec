<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="application">x</div>
<div role="application" onclick={f} onkeydown={f}>x</div>
<span role="application" onclick={f}>x</span>
<div role="application" onmousedown={f} tabindex="0">x</div>
<div role="application" onclick={f} aria-disabled="true">x</div>
<button role="application">x</button>
<li role="application">x</li>
<ul role="application"></ul>
<input role="application" type="checkbox">
<h1 role="application">x</h1>
<a href="/a" role="application">x</a>
<section aria-label="s" role="application" onclick={f}>x</section>
<header role="application">x</header>
<footer role="application">x</footer>
<td role="application" onclick={f}>x</td>
<th scope="row" role="application">x</th>
<fieldset role="application">x</fieldset>
<svelte:element this={tag} role="application" onclick={f}>x</svelte:element>
