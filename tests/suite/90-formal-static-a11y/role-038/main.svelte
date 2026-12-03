<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="searchbox">x</div>
<div role="searchbox" onclick={f} onkeydown={f}>x</div>
<span role="searchbox" onclick={f}>x</span>
<div role="searchbox" onmousedown={f} tabindex="0">x</div>
<div role="searchbox" onclick={f} aria-disabled="true">x</div>
<button role="searchbox">x</button>
<li role="searchbox">x</li>
<ul role="searchbox"></ul>
<input role="searchbox" type="checkbox">
<h1 role="searchbox">x</h1>
<a href="/a" role="searchbox">x</a>
<section aria-label="s" role="searchbox" onclick={f}>x</section>
<header role="searchbox">x</header>
<footer role="searchbox">x</footer>
<td role="searchbox" onclick={f}>x</td>
<th scope="row" role="searchbox">x</th>
<fieldset role="searchbox">x</fieldset>
<svelte:element this={tag} role="searchbox" onclick={f}>x</svelte:element>
