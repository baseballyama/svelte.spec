<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : { "$d": { "has space": { "$d": 0n }, "$d": 123456789, "a": new Map([]) }, "key": "l\nr\r" };
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
