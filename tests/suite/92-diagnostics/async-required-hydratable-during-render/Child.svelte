<script>
	import { hydratable } from 'svelte';

	const value = hydratable('key', () => {
		globalThis.__mark();
		return 1;
	});
</script>

<p>{value}</p>
