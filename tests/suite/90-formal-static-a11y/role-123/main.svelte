<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="presentation">x</div>
<div role="presentation" onclick={f} onkeydown={f}>x</div>
<span role="presentation" onclick={f}>x</span>
<div role="presentation" onmousedown={f} tabindex="0">x</div>
<div role="presentation" onclick={f} aria-disabled="true">x</div>
<button role="presentation">x</button>
<li role="presentation">x</li>
<ul role="presentation"></ul>
<input role="presentation" type="checkbox">
<h1 role="presentation">x</h1>
<a href="/a" role="presentation">x</a>
<section aria-label="s" role="presentation" onclick={f}>x</section>
<header role="presentation">x</header>
<footer role="presentation">x</footer>
<td role="presentation" onclick={f}>x</td>
<th scope="row" role="presentation">x</th>
<fieldset role="presentation">x</fieldset>
<svelte:element this={tag} role="presentation" onclick={f}>x</svelte:element>
