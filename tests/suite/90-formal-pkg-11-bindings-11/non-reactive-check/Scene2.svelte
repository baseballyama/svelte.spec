<script>
	let o = $state.raw({ a: 'x', b: 'y' });
</script>

<input bind:value={o.a} />
