<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="feed">x</div>
<div role="feed" onclick={f} onkeydown={f}>x</div>
<span role="feed" onclick={f}>x</span>
<div role="feed" onmousedown={f} tabindex="0">x</div>
<div role="feed" onclick={f} aria-disabled="true">x</div>
<button role="feed">x</button>
<li role="feed">x</li>
<ul role="feed"></ul>
<input role="feed" type="checkbox">
<h1 role="feed">x</h1>
<a href="/a" role="feed">x</a>
<section aria-label="s" role="feed" onclick={f}>x</section>
<header role="feed">x</header>
<footer role="feed">x</footer>
<td role="feed" onclick={f}>x</td>
<th scope="row" role="feed">x</th>
<fieldset role="feed">x</fieldset>
<svelte:element this={tag} role="feed" onclick={f}>x</svelte:element>
