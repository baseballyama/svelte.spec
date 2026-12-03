<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="directory">x</div>
<div role="directory" onclick={f} onkeydown={f}>x</div>
<span role="directory" onclick={f}>x</span>
<div role="directory" onmousedown={f} tabindex="0">x</div>
<div role="directory" onclick={f} aria-disabled="true">x</div>
<button role="directory">x</button>
<li role="directory">x</li>
<ul role="directory"></ul>
<input role="directory" type="checkbox">
<h1 role="directory">x</h1>
<a href="/a" role="directory">x</a>
<section aria-label="s" role="directory" onclick={f}>x</section>
<header role="directory">x</header>
<footer role="directory">x</footer>
<td role="directory" onclick={f}>x</td>
<th scope="row" role="directory">x</th>
<fieldset role="directory">x</fieldset>
<svelte:element this={tag} role="directory" onclick={f}>x</svelte:element>
