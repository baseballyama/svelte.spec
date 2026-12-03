<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="tablist">x</div>
<div role="tablist" onclick={f} onkeydown={f}>x</div>
<span role="tablist" onclick={f}>x</span>
<div role="tablist" onmousedown={f} tabindex="0">x</div>
<div role="tablist" onclick={f} aria-disabled="true">x</div>
<button role="tablist">x</button>
<li role="tablist">x</li>
<ul role="tablist"></ul>
<input role="tablist" type="checkbox">
<h1 role="tablist">x</h1>
<a href="/a" role="tablist">x</a>
<section aria-label="s" role="tablist" onclick={f}>x</section>
<header role="tablist">x</header>
<footer role="tablist">x</footer>
<td role="tablist" onclick={f}>x</td>
<th scope="row" role="tablist">x</th>
<fieldset role="tablist">x</fieldset>
<svelte:element this={tag} role="tablist" onclick={f}>x</svelte:element>
