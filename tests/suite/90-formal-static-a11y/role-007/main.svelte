<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="sectionhead">x</div>
<div role="sectionhead" onclick={f} onkeydown={f}>x</div>
<span role="sectionhead" onclick={f}>x</span>
<div role="sectionhead" onmousedown={f} tabindex="0">x</div>
<div role="sectionhead" onclick={f} aria-disabled="true">x</div>
<button role="sectionhead">x</button>
<li role="sectionhead">x</li>
<ul role="sectionhead"></ul>
<input role="sectionhead" type="checkbox">
<h1 role="sectionhead">x</h1>
<a href="/a" role="sectionhead">x</a>
<section aria-label="s" role="sectionhead" onclick={f}>x</section>
<header role="sectionhead">x</header>
<footer role="sectionhead">x</footer>
<td role="sectionhead" onclick={f}>x</td>
<th scope="row" role="sectionhead">x</th>
<fieldset role="sectionhead">x</fieldset>
<svelte:element this={tag} role="sectionhead" onclick={f}>x</svelte:element>
