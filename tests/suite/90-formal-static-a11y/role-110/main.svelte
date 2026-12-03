<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="insertion">x</div>
<div role="insertion" onclick={f} onkeydown={f}>x</div>
<span role="insertion" onclick={f}>x</span>
<div role="insertion" onmousedown={f} tabindex="0">x</div>
<div role="insertion" onclick={f} aria-disabled="true">x</div>
<button role="insertion">x</button>
<li role="insertion">x</li>
<ul role="insertion"></ul>
<input role="insertion" type="checkbox">
<h1 role="insertion">x</h1>
<a href="/a" role="insertion">x</a>
<section aria-label="s" role="insertion" onclick={f}>x</section>
<header role="insertion">x</header>
<footer role="insertion">x</footer>
<td role="insertion" onclick={f}>x</td>
<th scope="row" role="insertion">x</th>
<fieldset role="insertion">x</fieldset>
<svelte:element this={tag} role="insertion" onclick={f}>x</svelte:element>
