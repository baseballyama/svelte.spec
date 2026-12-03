<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : [Promise.resolve("-->"), { "b": new Date(86400000), "a": new URL("https://example.com/") }];
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
