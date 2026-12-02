<script>
	let { dynamic } = $props();
</script>

<div class="test">
	<div class="inner">
		<button type="submit">Blue</button>
	</div>
	<p><span>styled</span></p>
	<span class="foo"><span class="bar">{dynamic}</span></span>
</div>
<em>em</em>

<style>
	* { margin-left: 1px; }
	.test > div { color: blue; }
	div button { background-color: red; }
	div > div > button { background-color: blue; }
	p span { color: red; }
	.foo { font-style: italic; }
	.bar { font-weight: bold; }
	em, button { text-decoration: underline; }
	em::after { content: 'x'; }
	em:first-child { color: green; }
</style>
