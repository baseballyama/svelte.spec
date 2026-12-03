<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : [new Map([[[], ["", [0n, "\u2028\u2029", "😀"]]], [[], -1.5]]), new URL("http://localhost:5173/x/y"), [Promise.resolve({ "key": 123456789012345678901234567890n }), 123456789]];
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
