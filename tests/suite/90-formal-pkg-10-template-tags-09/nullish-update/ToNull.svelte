<script>
	let o = $state({ a: 1 });
</script>

{#snippet f({ a })}<i>{a}</i>{/snippet}{@render f(o)}<button onclick={() => { o = null }}>x</button>
