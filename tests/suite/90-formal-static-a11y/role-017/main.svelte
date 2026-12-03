<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="combobox">x</div>
<div role="combobox" onclick={f} onkeydown={f}>x</div>
<span role="combobox" onclick={f}>x</span>
<div role="combobox" onmousedown={f} tabindex="0">x</div>
<div role="combobox" onclick={f} aria-disabled="true">x</div>
<button role="combobox">x</button>
<li role="combobox">x</li>
<ul role="combobox"></ul>
<input role="combobox" type="checkbox">
<h1 role="combobox">x</h1>
<a href="/a" role="combobox">x</a>
<section aria-label="s" role="combobox" onclick={f}>x</section>
<header role="combobox">x</header>
<footer role="combobox">x</footer>
<td role="combobox" onclick={f}>x</td>
<th scope="row" role="combobox">x</th>
<fieldset role="combobox">x</fieldset>
<svelte:element this={tag} role="combobox" onclick={f}>x</svelte:element>
