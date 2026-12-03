<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="toolbar">x</div>
<div role="toolbar" onclick={f} onkeydown={f}>x</div>
<span role="toolbar" onclick={f}>x</span>
<div role="toolbar" onmousedown={f} tabindex="0">x</div>
<div role="toolbar" onclick={f} aria-disabled="true">x</div>
<button role="toolbar">x</button>
<li role="toolbar">x</li>
<ul role="toolbar"></ul>
<input role="toolbar" type="checkbox">
<h1 role="toolbar">x</h1>
<a href="/a" role="toolbar">x</a>
<section aria-label="s" role="toolbar" onclick={f}>x</section>
<header role="toolbar">x</header>
<footer role="toolbar">x</footer>
<td role="toolbar" onclick={f}>x</td>
<th scope="row" role="toolbar">x</th>
<fieldset role="toolbar">x</fieldset>
<svelte:element this={tag} role="toolbar" onclick={f}>x</svelte:element>
