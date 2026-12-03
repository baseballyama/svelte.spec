<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-foreword">x</div>
<div role="doc-foreword" onclick={f} onkeydown={f}>x</div>
<span role="doc-foreword" onclick={f}>x</span>
<div role="doc-foreword" onmousedown={f} tabindex="0">x</div>
<div role="doc-foreword" onclick={f} aria-disabled="true">x</div>
<button role="doc-foreword">x</button>
<li role="doc-foreword">x</li>
<ul role="doc-foreword"></ul>
<input role="doc-foreword" type="checkbox">
<h1 role="doc-foreword">x</h1>
<a href="/a" role="doc-foreword">x</a>
<section aria-label="s" role="doc-foreword" onclick={f}>x</section>
<header role="doc-foreword">x</header>
<footer role="doc-foreword">x</footer>
<td role="doc-foreword" onclick={f}>x</td>
<th scope="row" role="doc-foreword">x</th>
<fieldset role="doc-foreword">x</fieldset>
<svelte:element this={tag} role="doc-foreword" onclick={f}>x</svelte:element>
