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
		console.log(holder.includes(o));
	},
	1: () => {
		console.log(holder.includes(w));
	},
	2: () => {
		console.log(holder.includes(p));
	},
	3: () => {
		console.log(holder.includes(other));
	},
	4: () => {
		console.log(holder.includes(o, 1));
	},
	5: () => {
		console.log(holder.indexOf(o));
	},
	6: () => {
		console.log(holder.indexOf(w));
	},
	7: () => {
		console.log(holder.indexOf(p));
	},
	8: () => {
		console.log(holder.indexOf(other));
	},
	9: () => {
		console.log(holder.indexOf(o, 1));
	},
	10: () => {
		console.log(holder.lastIndexOf(o));
	},
	11: () => {
		console.log(holder.lastIndexOf(w));
	},
	12: () => {
		console.log(holder.lastIndexOf(p));
	},
	13: () => {
		console.log(holder.lastIndexOf(other));
	},
	14: () => {
		console.log(holder.lastIndexOf(o, 1));
	}
	};
</script>
