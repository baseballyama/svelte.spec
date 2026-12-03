<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="dialog">x</div>
<div role="dialog" onclick={f} onkeydown={f}>x</div>
<span role="dialog" onclick={f}>x</span>
<div role="dialog" onmousedown={f} tabindex="0">x</div>
<div role="dialog" onclick={f} aria-disabled="true">x</div>
<button role="dialog">x</button>
<li role="dialog">x</li>
<ul role="dialog"></ul>
<input role="dialog" type="checkbox">
<h1 role="dialog">x</h1>
<a href="/a" role="dialog">x</a>
<section aria-label="s" role="dialog" onclick={f}>x</section>
<header role="dialog">x</header>
<footer role="dialog">x</footer>
<td role="dialog" onclick={f}>x</td>
<th scope="row" role="dialog">x</th>
<fieldset role="dialog">x</fieldset>
<svelte:element this={tag} role="dialog" onclick={f}>x</svelte:element>
