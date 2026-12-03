<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="menuitemcheckbox">x</div>
<div role="menuitemcheckbox" onclick={f} onkeydown={f}>x</div>
<span role="menuitemcheckbox" onclick={f}>x</span>
<div role="menuitemcheckbox" onmousedown={f} tabindex="0">x</div>
<div role="menuitemcheckbox" onclick={f} aria-disabled="true">x</div>
<button role="menuitemcheckbox">x</button>
<li role="menuitemcheckbox">x</li>
<ul role="menuitemcheckbox"></ul>
<input role="menuitemcheckbox" type="checkbox">
<h1 role="menuitemcheckbox">x</h1>
<a href="/a" role="menuitemcheckbox">x</a>
<section aria-label="s" role="menuitemcheckbox" onclick={f}>x</section>
<header role="menuitemcheckbox">x</header>
<footer role="menuitemcheckbox">x</footer>
<td role="menuitemcheckbox" onclick={f}>x</td>
<th scope="row" role="menuitemcheckbox">x</th>
<fieldset role="menuitemcheckbox">x</fieldset>
<svelte:element this={tag} role="menuitemcheckbox" onclick={f}>x</svelte:element>
