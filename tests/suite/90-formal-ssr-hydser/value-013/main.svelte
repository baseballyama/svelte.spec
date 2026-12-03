<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : { "b": [new RegExp("a\u003cb", "g")], "a": Promise.resolve(new Set([new Date(1700000000000), 123456789012345678901234567890n])) };
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
