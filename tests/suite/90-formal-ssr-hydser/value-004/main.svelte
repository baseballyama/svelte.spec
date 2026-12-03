<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : new Set([{ "$d": new URL("https://example.com/"), "has space": new Map([[[], Promise.resolve(-0)], [[], new Date(86400000)]]), "x_y": new Map([["l\nr\r", { "x_y": 0n }]]) }, { "key": Promise.resolve([NaN, -12n]) }, [-12n]]);
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
