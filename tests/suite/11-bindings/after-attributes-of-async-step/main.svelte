<script>
	let v = $state('bound');
	const s = await Promise.resolve({ value: 'spread', title: 't' });
</script>

<input {...s} bind:value={v} />
