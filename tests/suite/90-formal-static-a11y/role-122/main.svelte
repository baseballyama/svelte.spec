<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="paragraph">x</div>
<div role="paragraph" onclick={f} onkeydown={f}>x</div>
<span role="paragraph" onclick={f}>x</span>
<div role="paragraph" onmousedown={f} tabindex="0">x</div>
<div role="paragraph" onclick={f} aria-disabled="true">x</div>
<button role="paragraph">x</button>
<li role="paragraph">x</li>
<ul role="paragraph"></ul>
<input role="paragraph" type="checkbox">
<h1 role="paragraph">x</h1>
<a href="/a" role="paragraph">x</a>
<section aria-label="s" role="paragraph" onclick={f}>x</section>
<header role="paragraph">x</header>
<footer role="paragraph">x</footer>
<td role="paragraph" onclick={f}>x</td>
<th scope="row" role="paragraph">x</th>
<fieldset role="paragraph">x</fieldset>
<svelte:element this={tag} role="paragraph" onclick={f}>x</svelte:element>
