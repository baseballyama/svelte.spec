<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="search">x</div>
<div role="search" onclick={f} onkeydown={f}>x</div>
<span role="search" onclick={f}>x</span>
<div role="search" onmousedown={f} tabindex="0">x</div>
<div role="search" onclick={f} aria-disabled="true">x</div>
<button role="search">x</button>
<li role="search">x</li>
<ul role="search"></ul>
<input role="search" type="checkbox">
<h1 role="search">x</h1>
<a href="/a" role="search">x</a>
<section aria-label="s" role="search" onclick={f}>x</section>
<header role="search">x</header>
<footer role="search">x</footer>
<td role="search" onclick={f}>x</td>
<th scope="row" role="search">x</th>
<fieldset role="search">x</fieldset>
<svelte:element this={tag} role="search" onclick={f}>x</svelte:element>
