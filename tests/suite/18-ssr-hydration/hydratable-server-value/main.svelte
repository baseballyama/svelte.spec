<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const side = () => globalThis.__ssr18_side ?? 'server';
	const make = () => ({ side: side(), n: 1, d: new Date(0), s: new Set([1, 2]), m: new Map([['x', [1n, undefined, -0]]]) });
	const a = hydratable('k', () => {
		console.log('fn1');
		return make();
	});
	const b = hydratable('k', () => {
		console.log('fn2');
		return make();
	});
	const other = hydratable('other', () => {
		console.log('fn3');
		return side();
	});
	console.log('same ' + (a === b));
	export const values = { a, b, other };
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{a.side} {other}</p>
