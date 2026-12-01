<script>
	import { hydratable } from 'svelte';
	await new Promise((r) => setTimeout(r, 5));
	const c = hydratable('child', () => {
		console.log('fn child');
		return 'child ' + (globalThis.__ssr18_side ?? 'server');
	});
</script>

<span>{c}</span>
