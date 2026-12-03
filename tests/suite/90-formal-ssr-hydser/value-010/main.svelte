<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr_hydser_side === 'client';
	export const value = hydratable('v', () => {
		console.log('fn');
		return client() ? 'client' : [Promise.resolve({ "$d": Promise.resolve("\u003c!--") }), { "x_y": new Set([new RegExp("[0-9]+", "gi"), Promise.resolve(false), [""]]), "b": Promise.resolve(new Date(-1000)), "$d": Promise.resolve({ "x_y": "日本" }) }, undefined];
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>x</p>
