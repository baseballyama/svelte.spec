<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const v = hydratable('k', () => {
		console.log('fn');
		return { side: globalThis.__ssr18_side ?? 'server', d: new Date(0) };
	});
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{v.side} {v.d instanceof Date}</p>
