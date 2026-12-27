<script>
	const o = { a: 'x', b: 'y' };
</script>

<input bind:value={() => o.a, (v) => (o.a = v)} />
