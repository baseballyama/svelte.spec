<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : new Set([new URL("https://example.com/a?b=1#c"), new Set([Promise.resolve("\u003c/script>\u003cscript>x\u003c/script>"), Promise.resolve(1), new URL("https://example.com/")]), new URL("https://example.com/")]);
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
