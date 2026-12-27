<script>
	import Next from './Child.svelte';
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	const a = { n: 1 };
	let items = $state([a]);
	let object = $state({ count: 0, list: [1], inner: { n: 1 } });
	let next;
	export const child = () => next;
	export const refs = () => ({ o, other, p, q, r, raw, a, items, object });
	export const ops = {
	0: () => {
		console.log(p === o);
	},
	1: () => {
		console.log(p !== o);
	},
	2: () => {
		console.log(p == o);
	},
	3: () => {
		console.log(p != o);
	},
	4: () => {
		console.log(items.includes(a));
	},
	5: () => {
		console.log(items.indexOf(a));
	},
	6: () => {
		console.log(items.lastIndexOf(a));
	},
	7: () => {
		console.log(p);
	},
	8: () => {
		console.error('x', p);
	},
	9: () => {
		(p.x ??= {}).n = 1;
	},
	10: () => {
		const v = (p.y = {});
	}
	};
</script>

<Next bind:this={next} object={object} />
