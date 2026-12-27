<script>
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	const w = new Proxy(p, {});
	const v = new Proxy(q, {});
	const holder = [1, w];
	export const refs = () => ({ o, other, p, q, r, raw, w, v, holder });
	export const ops = {
	0: () => {
		console.log(w === o);
	},
	1: () => {
		console.log(w === p);
	},
	2: () => {
		console.log(w === v);
	},
	3: () => {
		console.log(w === w);
	},
	4: () => {
		console.log(w === r);
	},
	5: () => {
		console.log(other === w);
	},
	6: () => {
		console.log(w !== o);
	},
	7: () => {
		console.log(w !== p);
	},
	8: () => {
		console.log(w !== v);
	},
	9: () => {
		console.log(w !== w);
	},
	10: () => {
		console.log(w !== r);
	},
	11: () => {
		console.log(other !== w);
	},
	12: () => {
		console.log(w == o);
	},
	13: () => {
		console.log(w == p);
	},
	14: () => {
		console.log(w == v);
	},
	15: () => {
		console.log(w == w);
	},
	16: () => {
		console.log(w == r);
	},
	17: () => {
		console.log(other == w);
	},
	18: () => {
		console.log(w != o);
	},
	19: () => {
		console.log(w != p);
	},
	20: () => {
		console.log(w != v);
	},
	21: () => {
		console.log(w != w);
	},
	22: () => {
		console.log(w != r);
	},
	23: () => {
		console.log(other != w);
	}
	};
</script>
