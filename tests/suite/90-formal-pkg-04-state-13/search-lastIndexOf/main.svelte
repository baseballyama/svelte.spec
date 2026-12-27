<script>
	const a = { n: 1 };
	const b = { n: 2 };
	const absent = { n: 3 };
	let items = $state([a, b, 5, a]);
	let p = $state(b);
	const list = [b, p, 5];
	export const refs = () => ({ a, b, absent, items, p, list });
	export const ops = {
	0: () => {
		console.log(items.lastIndexOf(a));
	},
	1: () => {
		console.log(items.lastIndexOf(a, 0));
	},
	2: () => {
		console.log(items.lastIndexOf(a, 1));
	},
	3: () => {
		console.log(items.lastIndexOf(a, 3));
	},
	4: () => {
		console.log(items.lastIndexOf(a, 4));
	},
	5: () => {
		console.log(items.lastIndexOf(a, 9));
	},
	6: () => {
		console.log(items.lastIndexOf(a, -1));
	},
	7: () => {
		console.log(items.lastIndexOf(a, -4));
	},
	8: () => {
		console.log(items.lastIndexOf(a, -9));
	},
	9: () => {
		console.log(items.lastIndexOf(b, 1));
	},
	10: () => {
		console.log(items.lastIndexOf(b, 2));
	},
	11: () => {
		console.log(items.lastIndexOf(absent));
	},
	12: () => {
		console.log(items.lastIndexOf(5));
	},
	13: () => {
		console.log(items.lastIndexOf(5, 3));
	},
	14: () => {
		console.log(items.lastIndexOf(items[1]));
	},
	15: () => {
		console.log(items.lastIndexOf(items[3], 3));
	},
	16: () => {
		console.log(list.lastIndexOf(b));
	},
	17: () => {
		console.log(list.lastIndexOf(b, 1));
	},
	18: () => {
		console.log(list.lastIndexOf(b, -3));
	},
	19: () => {
		console.log(list.lastIndexOf(p));
	},
	20: () => {
		console.log(list.lastIndexOf(a));
	}
	};
</script>
