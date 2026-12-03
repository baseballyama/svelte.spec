<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="button link">x</div>
<div role="button link" onclick={f} onkeydown={f}>x</div>
<span role="button link" onclick={f}>x</span>
<div role="button link" onmousedown={f} tabindex="0">x</div>
<div role="button link" onclick={f} aria-disabled="true">x</div>
<button role="button link">x</button>
<li role="button link">x</li>
<ul role="button link"></ul>
<input role="button link" type="checkbox">
<h1 role="button link">x</h1>
<a href="/a" role="button link">x</a>
<section aria-label="s" role="button link" onclick={f}>x</section>
<header role="button link">x</header>
<footer role="button link">x</footer>
<td role="button link" onclick={f}>x</td>
<th scope="row" role="button link">x</th>
<fieldset role="button link">x</fieldset>
<svelte:element this={tag} role="button link" onclick={f}>x</svelte:element>
