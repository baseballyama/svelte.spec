<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="marquee">x</div>
<div role="marquee" onclick={f} onkeydown={f}>x</div>
<span role="marquee" onclick={f}>x</span>
<div role="marquee" onmousedown={f} tabindex="0">x</div>
<div role="marquee" onclick={f} aria-disabled="true">x</div>
<button role="marquee">x</button>
<li role="marquee">x</li>
<ul role="marquee"></ul>
<input role="marquee" type="checkbox">
<h1 role="marquee">x</h1>
<a href="/a" role="marquee">x</a>
<section aria-label="s" role="marquee" onclick={f}>x</section>
<header role="marquee">x</header>
<footer role="marquee">x</footer>
<td role="marquee" onclick={f}>x</td>
<th scope="row" role="marquee">x</th>
<fieldset role="marquee">x</fieldset>
<svelte:element this={tag} role="marquee" onclick={f}>x</svelte:element>
