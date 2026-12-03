<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="tab">x</div>
<div role="tab" onclick={f} onkeydown={f}>x</div>
<span role="tab" onclick={f}>x</span>
<div role="tab" onmousedown={f} tabindex="0">x</div>
<div role="tab" onclick={f} aria-disabled="true">x</div>
<button role="tab">x</button>
<li role="tab">x</li>
<ul role="tab"></ul>
<input role="tab" type="checkbox">
<h1 role="tab">x</h1>
<a href="/a" role="tab">x</a>
<section aria-label="s" role="tab" onclick={f}>x</section>
<header role="tab">x</header>
<footer role="tab">x</footer>
<td role="tab" onclick={f}>x</td>
<th scope="row" role="tab">x</th>
<fieldset role="tab">x</fieldset>
<svelte:element this={tag} role="tab" onclick={f}>x</svelte:element>
