<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const client = globalThis.__ssr18_side === 'client';
	const a = hydratable('present', () => 'server');
	// only the client asks for this key, so the server transferred no value for it
	const b = client ? hydratable('absent', () => 'client') : 'none';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{a} {b}</p>
