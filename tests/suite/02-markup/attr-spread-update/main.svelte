<script>
	let o = $state({ a: '1', b: '2' });
</script>

<button onclick={() => (o = { a: '3' })}>go</button>
<div {...o}></div>
