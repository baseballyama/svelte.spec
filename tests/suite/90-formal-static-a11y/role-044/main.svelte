<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="tabpanel">x</div>
<div role="tabpanel" onclick={f} onkeydown={f}>x</div>
<span role="tabpanel" onclick={f}>x</span>
<div role="tabpanel" onmousedown={f} tabindex="0">x</div>
<div role="tabpanel" onclick={f} aria-disabled="true">x</div>
<button role="tabpanel">x</button>
<li role="tabpanel">x</li>
<ul role="tabpanel"></ul>
<input role="tabpanel" type="checkbox">
<h1 role="tabpanel">x</h1>
<a href="/a" role="tabpanel">x</a>
<section aria-label="s" role="tabpanel" onclick={f}>x</section>
<header role="tabpanel">x</header>
<footer role="tabpanel">x</footer>
<td role="tabpanel" onclick={f}>x</td>
<th scope="row" role="tabpanel">x</th>
<fieldset role="tabpanel">x</fieldset>
<svelte:element this={tag} role="tabpanel" onclick={f}>x</svelte:element>
