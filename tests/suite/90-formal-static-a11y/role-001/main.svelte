<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="composite">x</div>
<div role="composite" onclick={f} onkeydown={f}>x</div>
<span role="composite" onclick={f}>x</span>
<div role="composite" onmousedown={f} tabindex="0">x</div>
<div role="composite" onclick={f} aria-disabled="true">x</div>
<button role="composite">x</button>
<li role="composite">x</li>
<ul role="composite"></ul>
<input role="composite" type="checkbox">
<h1 role="composite">x</h1>
<a href="/a" role="composite">x</a>
<section aria-label="s" role="composite" onclick={f}>x</section>
<header role="composite">x</header>
<footer role="composite">x</footer>
<td role="composite" onclick={f}>x</td>
<th scope="row" role="composite">x</th>
<fieldset role="composite">x</fieldset>
<svelte:element this={tag} role="composite" onclick={f}>x</svelte:element>
