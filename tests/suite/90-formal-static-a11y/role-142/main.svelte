<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="switch checkbox">x</div>
<div role="switch checkbox" onclick={f} onkeydown={f}>x</div>
<span role="switch checkbox" onclick={f}>x</span>
<div role="switch checkbox" onmousedown={f} tabindex="0">x</div>
<div role="switch checkbox" onclick={f} aria-disabled="true">x</div>
<button role="switch checkbox">x</button>
<li role="switch checkbox">x</li>
<ul role="switch checkbox"></ul>
<input role="switch checkbox" type="checkbox">
<h1 role="switch checkbox">x</h1>
<a href="/a" role="switch checkbox">x</a>
<section aria-label="s" role="switch checkbox" onclick={f}>x</section>
<header role="switch checkbox">x</header>
<footer role="switch checkbox">x</footer>
<td role="switch checkbox" onclick={f}>x</td>
<th scope="row" role="switch checkbox">x</th>
<fieldset role="switch checkbox">x</fieldset>
<svelte:element this={tag} role="switch checkbox" onclick={f}>x</svelte:element>
