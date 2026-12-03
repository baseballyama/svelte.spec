<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : { "b": new URL("https://example.com/a?b=1#c"), "has space": [-Infinity], "key": new Map([[Infinity, 1], [[], 123456789012345678901234567890n]]) };
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
