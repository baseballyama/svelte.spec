<script>
	let o = $state({ a: 1 });
</script>

{#snippet f({ a } = { a: 2 })}<i>{a}</i>{/snippet}{@render f(o)}<button onclick={() => { o = undefined }}>x</button>
