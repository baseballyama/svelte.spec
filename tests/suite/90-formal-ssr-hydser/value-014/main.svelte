<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : [new Map([[[], new Map([[-12n, Promise.resolve(5e-324)], [[], { "x_y": -1.5 }]])], ["\u003c/script>\u003cscript>x\u003c/script>", []]]), NaN, ""];
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
