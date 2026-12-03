<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="linKk">x</div>
<div role="linKk" onclick={f} onkeydown={f}>x</div>
<span role="linKk" onclick={f}>x</span>
<div role="linKk" onmousedown={f} tabindex="0">x</div>
<div role="linKk" onclick={f} aria-disabled="true">x</div>
<button role="linKk">x</button>
<li role="linKk">x</li>
<ul role="linKk"></ul>
<input role="linKk" type="checkbox">
<h1 role="linKk">x</h1>
<a href="/a" role="linKk">x</a>
<section aria-label="s" role="linKk" onclick={f}>x</section>
<header role="linKk">x</header>
<footer role="linKk">x</footer>
<td role="linKk" onclick={f}>x</td>
<th scope="row" role="linKk">x</th>
<fieldset role="linKk">x</fieldset>
<svelte:element this={tag} role="linKk" onclick={f}>x</svelte:element>
