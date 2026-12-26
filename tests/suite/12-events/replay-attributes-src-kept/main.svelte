<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__replay_attributes_src_kept = (globalThis.__replay_attributes_src_kept ?? 0) + 1);
	const value = n === 1 ? 'server' : 'client';
</script>

<img alt="" src="https://example.com/{value}.png" title={value} onload={() => {}} onerror={() => {}} />
