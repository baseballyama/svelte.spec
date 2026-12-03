<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : [Promise.resolve(new Set(["", true, "l\nr\r"])), new Map([])];
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
