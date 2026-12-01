<script module>
	const config = await Promise.resolve({ label: 'go' });
</script>

<script>
	let count = $state(0);

	async function load() {
		await Promise.resolve();
		count += 1;
	}

	const later = $derived.by(async () => (await Promise.resolve(count)) + 1);
</script>

<button onclick={async () => await load()}>{config.label}</button>
<p>{count}</p>
<p>{later}</p>
