<script>
	let { object = $bindable({ count: 0, list: [1], inner: { n: 1 } }) } = $props();
	const key = 'count';
	export const refs = () => ({ object, key });
	export const ops = {
	0: () => {
		object.count += 1;
	},
	1: () => {
		object.count = 5;
	},
	2: () => {
		object['count'] = 6;
	},
	3: () => {
		object[key] = 7;
	},
	4: () => {
		object.inner.n += 1;
	},
	5: () => {
		object['inner'][key] = 1;
	},
	6: () => {
		object.list[0] = 2;
	},
	7: () => {
		object.fresh ??= {};
	},
	8: () => {
		object.inner = {};
	},
	9: () => {
		console.log((object.count += 1));
	},
	10: () => {
		object.count++;
	},
	11: () => {
		--object.count;
	},
	12: () => {
		object[key]--;
	},
	13: () => {
		++object.inner.n;
	},
	14: () => {
		console.log(object.count++, ++object.count);
	}
	};
</script>
