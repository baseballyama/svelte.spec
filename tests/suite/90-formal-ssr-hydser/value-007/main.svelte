<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : { "x_y": { "x_y": { "a": new URL("https://example.com/") }, "$d": new URL("https://example.com/a?b=1#c") } };
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
