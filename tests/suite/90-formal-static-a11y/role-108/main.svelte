<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="heading">x</div>
<div role="heading" onclick={f} onkeydown={f}>x</div>
<span role="heading" onclick={f}>x</span>
<div role="heading" onmousedown={f} tabindex="0">x</div>
<div role="heading" onclick={f} aria-disabled="true">x</div>
<button role="heading">x</button>
<li role="heading">x</li>
<ul role="heading"></ul>
<input role="heading" type="checkbox">
<h1 role="heading">x</h1>
<a href="/a" role="heading">x</a>
<section aria-label="s" role="heading" onclick={f}>x</section>
<header role="heading">x</header>
<footer role="heading">x</footer>
<td role="heading" onclick={f}>x</td>
<th scope="row" role="heading">x</th>
<fieldset role="heading">x</fieldset>
<svelte:element this={tag} role="heading" onclick={f}>x</svelte:element>
