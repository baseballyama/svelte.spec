<script>
	const F = (globalThis.__focused = [[], []]);
</script>

<input bind:focused={null, (v) => F[0].push(v)} />
<input bind:focused={null, (v) => F[1].push(v)} />
