<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="article">x</div>
<div role="article" onclick={f} onkeydown={f}>x</div>
<span role="article" onclick={f}>x</span>
<div role="article" onmousedown={f} tabindex="0">x</div>
<div role="article" onclick={f} aria-disabled="true">x</div>
<button role="article">x</button>
<li role="article">x</li>
<ul role="article"></ul>
<input role="article" type="checkbox">
<h1 role="article">x</h1>
<a href="/a" role="article">x</a>
<section aria-label="s" role="article" onclick={f}>x</section>
<header role="article">x</header>
<footer role="article">x</footer>
<td role="article" onclick={f}>x</td>
<th scope="row" role="article">x</th>
<fieldset role="article">x</fieldset>
<svelte:element this={tag} role="article" onclick={f}>x</svelte:element>
