<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="blockquote">x</div>
<div role="blockquote" onclick={f} onkeydown={f}>x</div>
<span role="blockquote" onclick={f}>x</span>
<div role="blockquote" onmousedown={f} tabindex="0">x</div>
<div role="blockquote" onclick={f} aria-disabled="true">x</div>
<button role="blockquote">x</button>
<li role="blockquote">x</li>
<ul role="blockquote"></ul>
<input role="blockquote" type="checkbox">
<h1 role="blockquote">x</h1>
<a href="/a" role="blockquote">x</a>
<section aria-label="s" role="blockquote" onclick={f}>x</section>
<header role="blockquote">x</header>
<footer role="blockquote">x</footer>
<td role="blockquote" onclick={f}>x</td>
<th scope="row" role="blockquote">x</th>
<fieldset role="blockquote">x</fieldset>
<svelte:element this={tag} role="blockquote" onclick={f}>x</svelte:element>
