<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="alert">x</div>
<div role="alert" onclick={f} onkeydown={f}>x</div>
<span role="alert" onclick={f}>x</span>
<div role="alert" onmousedown={f} tabindex="0">x</div>
<div role="alert" onclick={f} aria-disabled="true">x</div>
<button role="alert">x</button>
<li role="alert">x</li>
<ul role="alert"></ul>
<input role="alert" type="checkbox">
<h1 role="alert">x</h1>
<a href="/a" role="alert">x</a>
<section aria-label="s" role="alert" onclick={f}>x</section>
<header role="alert">x</header>
<footer role="alert">x</footer>
<td role="alert" onclick={f}>x</td>
<th scope="row" role="alert">x</th>
<fieldset role="alert">x</fieldset>
<svelte:element this={tag} role="alert" onclick={f}>x</svelte:element>
