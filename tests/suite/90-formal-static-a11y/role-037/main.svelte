<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="scrollbar">x</div>
<div role="scrollbar" onclick={f} onkeydown={f}>x</div>
<span role="scrollbar" onclick={f}>x</span>
<div role="scrollbar" onmousedown={f} tabindex="0">x</div>
<div role="scrollbar" onclick={f} aria-disabled="true">x</div>
<button role="scrollbar">x</button>
<li role="scrollbar">x</li>
<ul role="scrollbar"></ul>
<input role="scrollbar" type="checkbox">
<h1 role="scrollbar">x</h1>
<a href="/a" role="scrollbar">x</a>
<section aria-label="s" role="scrollbar" onclick={f}>x</section>
<header role="scrollbar">x</header>
<footer role="scrollbar">x</footer>
<td role="scrollbar" onclick={f}>x</td>
<th scope="row" role="scrollbar">x</th>
<fieldset role="scrollbar">x</fieldset>
<svelte:element this={tag} role="scrollbar" onclick={f}>x</svelte:element>
