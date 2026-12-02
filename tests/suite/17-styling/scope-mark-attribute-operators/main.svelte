<script>
	let { dynamic } = $props();
</script>

<div>
	<p data-a="foobarbaz">a1</p><p data-a="fooBARbaz">a2</p>
	<p data-b="bar">b1</p><p data-b="baz">b2</p>
	<p data-c="BAR">c1</p><p data-c="BAZ">c2</p>
	<p data-d={dynamic}>d1</p><p data-d="baz">d2</p>
	<p data-e="bar">e1</p><p data-e="bar-baz">e2</p><p data-e="baz-bar">e3</p>
	<p data-f="barbaz">f1</p><p data-f="bazbar">f2</p>
	<p data-g="bazbar">g1</p><p data-g="barbaz">g2</p>
	<p data-h="qux bar">h1</p><p data-h="qux baz">h2</p>
	<video autoplay muted></video><video muted></video>
	<i class="probe"></i>
</div>

<style>
	[data-a*='bar'] { color: red; }
	[data-b='bar'] { color: red; }
	[data-c='bar' i] { color: red; }
	[data-d='bar'] { color: red; }
	[data-e|='bar'] { color: red; }
	[data-f^='bar'] { color: red; }
	[data-g$='bar'] { color: red; }
	[data-h~='bar'] { color: red; }
	[autoplay] { color: red; }
	.probe { outline-style: dotted; }
</style>
