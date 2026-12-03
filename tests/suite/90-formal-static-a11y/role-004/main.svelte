<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="range">x</div>
<div role="range" onclick={f} onkeydown={f}>x</div>
<span role="range" onclick={f}>x</span>
<div role="range" onmousedown={f} tabindex="0">x</div>
<div role="range" onclick={f} aria-disabled="true">x</div>
<button role="range">x</button>
<li role="range">x</li>
<ul role="range"></ul>
<input role="range" type="checkbox">
<h1 role="range">x</h1>
<a href="/a" role="range">x</a>
<section aria-label="s" role="range" onclick={f}>x</section>
<header role="range">x</header>
<footer role="range">x</footer>
<td role="range" onclick={f}>x</td>
<th scope="row" role="range">x</th>
<fieldset role="range">x</fieldset>
<svelte:element this={tag} role="range" onclick={f}>x</svelte:element>
