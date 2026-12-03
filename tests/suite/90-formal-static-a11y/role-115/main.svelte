<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="mark">x</div>
<div role="mark" onclick={f} onkeydown={f}>x</div>
<span role="mark" onclick={f}>x</span>
<div role="mark" onmousedown={f} tabindex="0">x</div>
<div role="mark" onclick={f} aria-disabled="true">x</div>
<button role="mark">x</button>
<li role="mark">x</li>
<ul role="mark"></ul>
<input role="mark" type="checkbox">
<h1 role="mark">x</h1>
<a href="/a" role="mark">x</a>
<section aria-label="s" role="mark" onclick={f}>x</section>
<header role="mark">x</header>
<footer role="mark">x</footer>
<td role="mark" onclick={f}>x</td>
<th scope="row" role="mark">x</th>
<fieldset role="mark">x</fieldset>
<svelte:element this={tag} role="mark" onclick={f}>x</svelte:element>
