<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="complementary">x</div>
<div role="complementary" onclick={f} onkeydown={f}>x</div>
<span role="complementary" onclick={f}>x</span>
<div role="complementary" onmousedown={f} tabindex="0">x</div>
<div role="complementary" onclick={f} aria-disabled="true">x</div>
<button role="complementary">x</button>
<li role="complementary">x</li>
<ul role="complementary"></ul>
<input role="complementary" type="checkbox">
<h1 role="complementary">x</h1>
<a href="/a" role="complementary">x</a>
<section aria-label="s" role="complementary" onclick={f}>x</section>
<header role="complementary">x</header>
<footer role="complementary">x</footer>
<td role="complementary" onclick={f}>x</td>
<th scope="row" role="complementary">x</th>
<fieldset role="complementary">x</fieldset>
<svelte:element this={tag} role="complementary" onclick={f}>x</svelte:element>
