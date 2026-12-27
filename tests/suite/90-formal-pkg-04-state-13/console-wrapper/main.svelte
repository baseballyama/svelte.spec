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
		console.log(w);
	},
	1: () => {
		console.error('x', w, 1);
	},
	2: () => {
		console.log(holder);
	},
	3: () => {
		console['log'](w);
	}
	};
</script>
