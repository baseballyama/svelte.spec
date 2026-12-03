<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="listbox">x</div>
<div role="listbox" onclick={f} onkeydown={f}>x</div>
<span role="listbox" onclick={f}>x</span>
<div role="listbox" onmousedown={f} tabindex="0">x</div>
<div role="listbox" onclick={f} aria-disabled="true">x</div>
<button role="listbox">x</button>
<li role="listbox">x</li>
<ul role="listbox"></ul>
<input role="listbox" type="checkbox">
<h1 role="listbox">x</h1>
<a href="/a" role="listbox">x</a>
<section aria-label="s" role="listbox" onclick={f}>x</section>
<header role="listbox">x</header>
<footer role="listbox">x</footer>
<td role="listbox" onclick={f}>x</td>
<th scope="row" role="listbox">x</th>
<fieldset role="listbox">x</fieldset>
<svelte:element this={tag} role="listbox" onclick={f}>x</svelte:element>
