<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="textbox">x</div>
<div role="textbox" onclick={f} onkeydown={f}>x</div>
<span role="textbox" onclick={f}>x</span>
<div role="textbox" onmousedown={f} tabindex="0">x</div>
<div role="textbox" onclick={f} aria-disabled="true">x</div>
<button role="textbox">x</button>
<li role="textbox">x</li>
<ul role="textbox"></ul>
<input role="textbox" type="checkbox">
<h1 role="textbox">x</h1>
<a href="/a" role="textbox">x</a>
<section aria-label="s" role="textbox" onclick={f}>x</section>
<header role="textbox">x</header>
<footer role="textbox">x</footer>
<td role="textbox" onclick={f}>x</td>
<th scope="row" role="textbox">x</th>
<fieldset role="textbox">x</fieldset>
<svelte:element this={tag} role="textbox" onclick={f}>x</svelte:element>
