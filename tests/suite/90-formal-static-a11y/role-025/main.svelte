<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="link">x</div>
<div role="link" onclick={f} onkeydown={f}>x</div>
<span role="link" onclick={f}>x</span>
<div role="link" onmousedown={f} tabindex="0">x</div>
<div role="link" onclick={f} aria-disabled="true">x</div>
<button role="link">x</button>
<li role="link">x</li>
<ul role="link"></ul>
<input role="link" type="checkbox">
<h1 role="link">x</h1>
<a href="/a" role="link">x</a>
<section aria-label="s" role="link" onclick={f}>x</section>
<header role="link">x</header>
<footer role="link">x</footer>
<td role="link" onclick={f}>x</td>
<th scope="row" role="link">x</th>
<fieldset role="link">x</fieldset>
<svelte:element this={tag} role="link" onclick={f}>x</svelte:element>
