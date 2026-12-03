<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="progressbar">x</div>
<div role="progressbar" onclick={f} onkeydown={f}>x</div>
<span role="progressbar" onclick={f}>x</span>
<div role="progressbar" onmousedown={f} tabindex="0">x</div>
<div role="progressbar" onclick={f} aria-disabled="true">x</div>
<button role="progressbar">x</button>
<li role="progressbar">x</li>
<ul role="progressbar"></ul>
<input role="progressbar" type="checkbox">
<h1 role="progressbar">x</h1>
<a href="/a" role="progressbar">x</a>
<section aria-label="s" role="progressbar" onclick={f}>x</section>
<header role="progressbar">x</header>
<footer role="progressbar">x</footer>
<td role="progressbar" onclick={f}>x</td>
<th scope="row" role="progressbar">x</th>
<fieldset role="progressbar">x</fieldset>
<svelte:element this={tag} role="progressbar" onclick={f}>x</svelte:element>
