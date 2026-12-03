<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="listitem">x</div>
<div role="listitem" onclick={f} onkeydown={f}>x</div>
<span role="listitem" onclick={f}>x</span>
<div role="listitem" onmousedown={f} tabindex="0">x</div>
<div role="listitem" onclick={f} aria-disabled="true">x</div>
<button role="listitem">x</button>
<li role="listitem">x</li>
<ul role="listitem"></ul>
<input role="listitem" type="checkbox">
<h1 role="listitem">x</h1>
<a href="/a" role="listitem">x</a>
<section aria-label="s" role="listitem" onclick={f}>x</section>
<header role="listitem">x</header>
<footer role="listitem">x</footer>
<td role="listitem" onclick={f}>x</td>
<th scope="row" role="listitem">x</th>
<fieldset role="listitem">x</fieldset>
<svelte:element this={tag} role="listitem" onclick={f}>x</svelte:element>
