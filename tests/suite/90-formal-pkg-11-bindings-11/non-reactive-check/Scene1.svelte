<script>
	const o = $state({ a: 'x' });
</script>

<input bind:value={o.a} />
