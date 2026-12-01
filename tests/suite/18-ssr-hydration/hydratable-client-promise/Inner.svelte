<script>
	import { hydratable } from 'svelte';
	const v = await hydratable('k', () => {
		console.log('fn');
		return Promise.resolve(globalThis.__ssr18_side ?? 'server');
	});
</script>

<p>{v}</p>
