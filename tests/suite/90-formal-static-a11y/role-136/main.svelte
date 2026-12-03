<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="timer">x</div>
<div role="timer" onclick={f} onkeydown={f}>x</div>
<span role="timer" onclick={f}>x</span>
<div role="timer" onmousedown={f} tabindex="0">x</div>
<div role="timer" onclick={f} aria-disabled="true">x</div>
<button role="timer">x</button>
<li role="timer">x</li>
<ul role="timer"></ul>
<input role="timer" type="checkbox">
<h1 role="timer">x</h1>
<a href="/a" role="timer">x</a>
<section aria-label="s" role="timer" onclick={f}>x</section>
<header role="timer">x</header>
<footer role="timer">x</footer>
<td role="timer" onclick={f}>x</td>
<th scope="row" role="timer">x</th>
<fieldset role="timer">x</fieldset>
<svelte:element this={tag} role="timer" onclick={f}>x</svelte:element>
