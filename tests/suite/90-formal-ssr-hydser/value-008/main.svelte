<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : new Set(["z\u0000z", "日本", [{ "a": ["q\"b\\s", "q\"b\\s"], "x_y": 1, "key": Infinity }, ["日本"]]]);
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
