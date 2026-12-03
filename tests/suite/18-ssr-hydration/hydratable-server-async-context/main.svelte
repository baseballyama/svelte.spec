<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	// the test hydrates a copy with __ssr18_side = 'client': that copy reads both keys before its
	// first await, while it is hydrating, so that it receives the values that the server transferred
	const client = globalThis.__ssr18_side === 'client';
	const fn = (key) => () => {
		console.log('fn ' + key);
		return key + ' ' + (globalThis.__ssr18_side ?? 'server');
	};
	const early = client ? { after: hydratable('after', fn('after')), child: hydratable('child', fn('child')) } : null;
	export const api = { hydrate, unmount, flushSync, Self };
	export const values = { early };
	await new Promise((r) => setTimeout(r, 5));
	const after = client ? early.after : hydratable('after', fn('after'));
</script>

<p>{after}</p>
<Child value={early?.child} />
