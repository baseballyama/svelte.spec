<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let v;
	try {
		v = hydratable('k', () => {
			console.log('fn');
			return { side: globalThis.__ssr18_side ?? 'server', d: new Date(0), n: [1n, -0, NaN] };
		});
	} catch {
		// the instance hydrated by the harness runs without the script of the head
		v = { side: 'missing', d: new Date(0), n: [] };
	}
	export const values = { v };
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{v.side} {v.d instanceof Date}</p>
