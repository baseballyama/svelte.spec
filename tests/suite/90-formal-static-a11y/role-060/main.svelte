<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="deletion">x</div>
<div role="deletion" onclick={f} onkeydown={f}>x</div>
<span role="deletion" onclick={f}>x</span>
<div role="deletion" onmousedown={f} tabindex="0">x</div>
<div role="deletion" onclick={f} aria-disabled="true">x</div>
<button role="deletion">x</button>
<li role="deletion">x</li>
<ul role="deletion"></ul>
<input role="deletion" type="checkbox">
<h1 role="deletion">x</h1>
<a href="/a" role="deletion">x</a>
<section aria-label="s" role="deletion" onclick={f}>x</section>
<header role="deletion">x</header>
<footer role="deletion">x</footer>
<td role="deletion" onclick={f}>x</td>
<th scope="row" role="deletion">x</th>
<fieldset role="deletion">x</fieldset>
<svelte:element this={tag} role="deletion" onclick={f}>x</svelte:element>
