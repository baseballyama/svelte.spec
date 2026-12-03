<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="  ">x</div>
<div role="  " onclick={f} onkeydown={f}>x</div>
<span role="  " onclick={f}>x</span>
<div role="  " onmousedown={f} tabindex="0">x</div>
<div role="  " onclick={f} aria-disabled="true">x</div>
<button role="  ">x</button>
<li role="  ">x</li>
<ul role="  "></ul>
<input role="  " type="checkbox">
<h1 role="  ">x</h1>
<a href="/a" role="  ">x</a>
<section aria-label="s" role="  " onclick={f}>x</section>
<header role="  ">x</header>
<footer role="  ">x</footer>
<td role="  " onclick={f}>x</td>
<th scope="row" role="  ">x</th>
<fieldset role="  ">x</fieldset>
<svelte:element this={tag} role="  " onclick={f}>x</svelte:element>
