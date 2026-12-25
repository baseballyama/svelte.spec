<script>
	let { a: [d] } = $derived({ a: [''] });
</script>

<input bind:value={d} />
