<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_link_href = (globalThis.__attr_hydration_link_href ?? 0) + 1);
	const href = n === 1 ? '/server.css' : '/client.css';
</script>

<link rel="stylesheet" {href} />
<a {href}>a</a>
