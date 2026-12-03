<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="caption">x</div>
<div role="caption" onclick={f} onkeydown={f}>x</div>
<span role="caption" onclick={f}>x</span>
<div role="caption" onmousedown={f} tabindex="0">x</div>
<div role="caption" onclick={f} aria-disabled="true">x</div>
<button role="caption">x</button>
<li role="caption">x</li>
<ul role="caption"></ul>
<input role="caption" type="checkbox">
<h1 role="caption">x</h1>
<a href="/a" role="caption">x</a>
<section aria-label="s" role="caption" onclick={f}>x</section>
<header role="caption">x</header>
<footer role="caption">x</footer>
<td role="caption" onclick={f}>x</td>
<th scope="row" role="caption">x</th>
<fieldset role="caption">x</fieldset>
<svelte:element this={tag} role="caption" onclick={f}>x</svelte:element>
