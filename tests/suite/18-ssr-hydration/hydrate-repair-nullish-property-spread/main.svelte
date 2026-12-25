<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__hydrate_repair_nullish_property_spread = (globalThis.__hydrate_repair_nullish_property_spread ?? 0) + 1);
	const server = n === 1;
</script>

<input {...{ value: server ? 'server' : undefined }} />
<input {...{ value: server ? 'server' : null }} />
<input type="checkbox" {...{ checked: server ? true : undefined }} />
<input type="checkbox" {...{ checked: server ? true : null }} />
