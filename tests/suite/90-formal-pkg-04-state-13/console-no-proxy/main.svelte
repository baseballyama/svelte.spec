<script>
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	export const refs = () => ({ o, other, p, q, r, raw });
	export const ops = {
	0: () => {
		console.log(o);
	},
	1: () => {
		console.log({ p });
	},
	2: () => {
		console.log([p]);
	},
	3: () => {
		console.log(raw);
	},
	4: () => {
		console.log(p.n, 'x', null, undefined);
	},
	5: () => {
		console.log();
	},
	6: () => {
		console.log(...[1, 2]);
	},
	7: () => {
		console.warn(o);
	}
	};
</script>
