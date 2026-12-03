<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="form">x</div>
<div role="form" onclick={f} onkeydown={f}>x</div>
<span role="form" onclick={f}>x</span>
<div role="form" onmousedown={f} tabindex="0">x</div>
<div role="form" onclick={f} aria-disabled="true">x</div>
<button role="form">x</button>
<li role="form">x</li>
<ul role="form"></ul>
<input role="form" type="checkbox">
<h1 role="form">x</h1>
<a href="/a" role="form">x</a>
<section aria-label="s" role="form" onclick={f}>x</section>
<header role="form">x</header>
<footer role="form">x</footer>
<td role="form" onclick={f}>x</td>
<th scope="row" role="form">x</th>
<fieldset role="form">x</fieldset>
<svelte:element this={tag} role="form" onclick={f}>x</svelte:element>
