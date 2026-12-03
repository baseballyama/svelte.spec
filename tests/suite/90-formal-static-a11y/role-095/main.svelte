<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div role="doc-qna">x</div>
<div role="doc-qna" onclick={f} onkeydown={f}>x</div>
<span role="doc-qna" onclick={f}>x</span>
<div role="doc-qna" onmousedown={f} tabindex="0">x</div>
<div role="doc-qna" onclick={f} aria-disabled="true">x</div>
<button role="doc-qna">x</button>
<li role="doc-qna">x</li>
<ul role="doc-qna"></ul>
<input role="doc-qna" type="checkbox">
<h1 role="doc-qna">x</h1>
<a href="/a" role="doc-qna">x</a>
<section aria-label="s" role="doc-qna" onclick={f}>x</section>
<header role="doc-qna">x</header>
<footer role="doc-qna">x</footer>
<td role="doc-qna" onclick={f}>x</td>
<th scope="row" role="doc-qna">x</th>
<fieldset role="doc-qna">x</fieldset>
<svelte:element this={tag} role="doc-qna" onclick={f}>x</svelte:element>
