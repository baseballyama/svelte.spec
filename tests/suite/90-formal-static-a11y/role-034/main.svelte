<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="radiogroup">x</div>
<div role="radiogroup" onclick={f} onkeydown={f}>x</div>
<span role="radiogroup" onclick={f}>x</span>
<div role="radiogroup" onmousedown={f} tabindex="0">x</div>
<div role="radiogroup" onclick={f} aria-disabled="true">x</div>
<button role="radiogroup">x</button>
<li role="radiogroup">x</li>
<ul role="radiogroup"></ul>
<input role="radiogroup" type="checkbox">
<h1 role="radiogroup">x</h1>
<a href="/a" role="radiogroup">x</a>
<section aria-label="s" role="radiogroup" onclick={f}>x</section>
<header role="radiogroup">x</header>
<footer role="radiogroup">x</footer>
<td role="radiogroup" onclick={f}>x</td>
<th scope="row" role="radiogroup">x</th>
<fieldset role="radiogroup">x</fieldset>
<svelte:element this={tag} role="radiogroup" onclick={f}>x</svelte:element>
