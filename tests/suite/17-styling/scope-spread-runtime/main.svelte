<script>
	let props = $state({ class: 'foo' });
</script>

<button onclick={() => (props = { title: 'x' })}>change</button>
<div {...props}>Big red</div>

<style>
	.foo { color: red; }
	[title] { font-weight: bold; }
</style>
