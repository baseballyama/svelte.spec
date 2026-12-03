<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="table">x</div>
<div role="table" onclick={f} onkeydown={f}>x</div>
<span role="table" onclick={f}>x</span>
<div role="table" onmousedown={f} tabindex="0">x</div>
<div role="table" onclick={f} aria-disabled="true">x</div>
<button role="table">x</button>
<li role="table">x</li>
<ul role="table"></ul>
<input role="table" type="checkbox">
<h1 role="table">x</h1>
<a href="/a" role="table">x</a>
<section aria-label="s" role="table" onclick={f}>x</section>
<header role="table">x</header>
<footer role="table">x</footer>
<td role="table" onclick={f}>x</td>
<th scope="row" role="table">x</th>
<fieldset role="table">x</fieldset>
<svelte:element this={tag} role="table" onclick={f}>x</svelte:element>
