<script>
	import { hydratable } from 'svelte';
	const make = () => ({ n: 1, d: new Date(0), s: new Set([1, 2]), m: new Map([['x', [1n, undefined, -0]]]) });
	const a = hydratable('k', () => {
		console.log('fn1');
		return make();
	});
	const b = hydratable('k', () => {
		console.log('fn2');
		return make();
	});
	const other = hydratable('other', () => 'second');
	// an equal primitive under the same key, awaited (server-side-rendering/hydratable-clobbering-but-ok)
	const p1 = await hydratable('prim', () => 'first');
	const p2 = await hydratable('prim', () => 'first');
</script>

<p>{a === b} {a.n} {other} {p1} {p2}</p>
