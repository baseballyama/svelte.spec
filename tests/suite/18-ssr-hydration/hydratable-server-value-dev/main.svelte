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
</script>

<p>{a === b} {a.n} {other}</p>
