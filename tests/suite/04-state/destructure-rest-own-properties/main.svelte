<script>
	const settings = Object.create({ theme: 'dark' });
	settings.id = 1;
	settings.size = 12;

	let { id, ...rest } = $state(settings);
	let { id: raw_id, ...raw_rest } = $state.raw(settings);
</script>

<p>{Object.keys(rest).join()}</p>
<p>{Object.keys(raw_rest).join()}</p>
