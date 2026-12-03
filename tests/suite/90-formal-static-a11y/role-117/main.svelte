<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="math">x</div>
<div role="math" onclick={f} onkeydown={f}>x</div>
<span role="math" onclick={f}>x</span>
<div role="math" onmousedown={f} tabindex="0">x</div>
<div role="math" onclick={f} aria-disabled="true">x</div>
<button role="math">x</button>
<li role="math">x</li>
<ul role="math"></ul>
<input role="math" type="checkbox">
<h1 role="math">x</h1>
<a href="/a" role="math">x</a>
<section aria-label="s" role="math" onclick={f}>x</section>
<header role="math">x</header>
<footer role="math">x</footer>
<td role="math" onclick={f}>x</td>
<th scope="row" role="math">x</th>
<fieldset role="math">x</fieldset>
<svelte:element this={tag} role="math" onclick={f}>x</svelte:element>
