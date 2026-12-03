<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="alertdialog">x</div>
<div role="alertdialog" onclick={f} onkeydown={f}>x</div>
<span role="alertdialog" onclick={f}>x</span>
<div role="alertdialog" onmousedown={f} tabindex="0">x</div>
<div role="alertdialog" onclick={f} aria-disabled="true">x</div>
<button role="alertdialog">x</button>
<li role="alertdialog">x</li>
<ul role="alertdialog"></ul>
<input role="alertdialog" type="checkbox">
<h1 role="alertdialog">x</h1>
<a href="/a" role="alertdialog">x</a>
<section aria-label="s" role="alertdialog" onclick={f}>x</section>
<header role="alertdialog">x</header>
<footer role="alertdialog">x</footer>
<td role="alertdialog" onclick={f}>x</td>
<th scope="row" role="alertdialog">x</th>
<fieldset role="alertdialog">x</fieldset>
<svelte:element this={tag} role="alertdialog" onclick={f}>x</svelte:element>
