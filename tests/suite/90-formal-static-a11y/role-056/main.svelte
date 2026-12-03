<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="code">x</div>
<div role="code" onclick={f} onkeydown={f}>x</div>
<span role="code" onclick={f}>x</span>
<div role="code" onmousedown={f} tabindex="0">x</div>
<div role="code" onclick={f} aria-disabled="true">x</div>
<button role="code">x</button>
<li role="code">x</li>
<ul role="code"></ul>
<input role="code" type="checkbox">
<h1 role="code">x</h1>
<a href="/a" role="code">x</a>
<section aria-label="s" role="code" onclick={f}>x</section>
<header role="code">x</header>
<footer role="code">x</footer>
<td role="code" onclick={f}>x</td>
<th scope="row" role="code">x</th>
<fieldset role="code">x</fieldset>
<svelte:element this={tag} role="code" onclick={f}>x</svelte:element>
