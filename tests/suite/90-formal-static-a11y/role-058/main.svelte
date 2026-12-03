<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="contentinfo">x</div>
<div role="contentinfo" onclick={f} onkeydown={f}>x</div>
<span role="contentinfo" onclick={f}>x</span>
<div role="contentinfo" onmousedown={f} tabindex="0">x</div>
<div role="contentinfo" onclick={f} aria-disabled="true">x</div>
<button role="contentinfo">x</button>
<li role="contentinfo">x</li>
<ul role="contentinfo"></ul>
<input role="contentinfo" type="checkbox">
<h1 role="contentinfo">x</h1>
<a href="/a" role="contentinfo">x</a>
<section aria-label="s" role="contentinfo" onclick={f}>x</section>
<header role="contentinfo">x</header>
<footer role="contentinfo">x</footer>
<td role="contentinfo" onclick={f}>x</td>
<th scope="row" role="contentinfo">x</th>
<fieldset role="contentinfo">x</fieldset>
<svelte:element this={tag} role="contentinfo" onclick={f}>x</svelte:element>
