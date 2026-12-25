<script>
	const settings = Object.create({ theme: 'dark' });
	settings.id = 1;
	settings.size = 12;

	let { id, ...rest } = $derived(settings);
</script>

<p>{Object.keys(rest).join()}</p>
