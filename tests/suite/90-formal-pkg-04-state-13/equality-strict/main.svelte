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
		console.log(p === o);
	},
	1: () => {
		console.log(o === p);
	},
	2: () => {
		console.log(p === q);
	},
	3: () => {
		console.log(p === p);
	},
	4: () => {
		console.log(p === r);
	},
	5: () => {
		console.log(o === o);
	},
	6: () => {
		console.log(o === other);
	},
	7: () => {
		console.log(raw.inner === o);
	},
	8: () => {
		console.log(p.n === o.n);
	},
	9: () => {
		console.log(p === undefined);
	},
	10: () => {
		console.log(null === p);
	},
	11: () => {
		console.log(p === 1);
	},
	12: () => {
		console.log(p !== o);
	},
	13: () => {
		console.log(o !== p);
	},
	14: () => {
		console.log(p !== q);
	},
	15: () => {
		console.log(p !== p);
	},
	16: () => {
		console.log(p !== r);
	},
	17: () => {
		console.log(o !== o);
	},
	18: () => {
		console.log(o !== other);
	},
	19: () => {
		console.log(raw.inner !== o);
	},
	20: () => {
		console.log(p.n !== o.n);
	},
	21: () => {
		console.log(p !== undefined);
	},
	22: () => {
		console.log(null !== p);
	},
	23: () => {
		console.log(p !== 1);
	}
	};
</script>
