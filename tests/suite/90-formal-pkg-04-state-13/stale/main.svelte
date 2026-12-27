<script>
	const plain = { x: null };
	const key = 'k';
	let o = $state({ n: 0, zero: 0, set: {} });
	let p = $state({ n: 1 });
	export const refs = () => ({ plain, key, o, p });
	export const ops = {
	0: () => {
		(o.x = {}).a = 1;
	},
	1: () => {
		console.log(o.x === (o.x = {}));
	},
	2: () => {
		(o.list ??= [0])[0] = 5;
	},
	3: () => {
		(o.list ??= []).length;
	},
	4: () => {
		const v = (o.zero ||= {});
	},
	5: () => {
		const v = (o.set &&= {});
	},
	6: () => {
		const v = (o.none &&= {});
	},
	7: () => {
		const v = (o.none ??= 1);
	},
	8: () => {
		const v = (o.set ||= {});
	},
	9: () => {
		const v = (o.y = p);
	},
	10: () => {
		const v = (o.y = plain);
	},
	11: () => {
		const v = (o.y = 1);
	},
	12: () => {
		const v = (o['k'] = {});
	},
	13: () => {
		const v = (o[key] = {});
	},
	14: () => {
		const v = (o.set.deep = {});
	},
	15: () => {
		const v = (plain.x = {});
	},
	16: () => {
		const v = (plain.x = p);
	},
	17: () => {
		const v = (o.n += 1);
	},
	18: () => {
		o.x = {};
	},
	19: () => {
		o.fresh ??= {};
	},
	20: () => {
		o.zero ||= {};
	},
	21: () => {
		o.set &&= {};
	},
	22: () => {
		o.b = o.c = {};
	}
	};
</script>
