<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const client = globalThis.__ssr18_side === 'client';
	let a;
	try {
		a = hydratable('present', () => {
			console.log('fn present');
			return 'server';
		});
	} catch {
		// the instance hydrated by the harness runs without the script of the head
		a = 'missing';
	}
	if (client) console.log('present ' + a);
	// only the client asks for this key, so the server transferred no value for it
	const b = client ? hydratable('absent', () => 'client') : 'none';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{a} {b}</p>
