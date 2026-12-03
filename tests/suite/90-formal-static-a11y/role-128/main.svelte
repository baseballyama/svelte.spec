<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="separator">x</div>
<div role="separator" onclick={f} onkeydown={f}>x</div>
<span role="separator" onclick={f}>x</span>
<div role="separator" onmousedown={f} tabindex="0">x</div>
<div role="separator" onclick={f} aria-disabled="true">x</div>
<button role="separator">x</button>
<li role="separator">x</li>
<ul role="separator"></ul>
<input role="separator" type="checkbox">
<h1 role="separator">x</h1>
<a href="/a" role="separator">x</a>
<section aria-label="s" role="separator" onclick={f}>x</section>
<header role="separator">x</header>
<footer role="separator">x</footer>
<td role="separator" onclick={f}>x</td>
<th scope="row" role="separator">x</th>
<fieldset role="separator">x</fieldset>
<svelte:element this={tag} role="separator" onclick={f}>x</svelte:element>
