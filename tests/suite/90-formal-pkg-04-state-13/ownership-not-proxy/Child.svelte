<script>
	let { object } = $props();
	const key = 'count';
	export const refs = () => ({ object, key });
	export const ops = {
	0: () => {
		object.count = 1;
	},
	1: () => {
		object.inner.n += 1;
	},
	2: () => {
		object.inner.deep.n = 3;
	},
	3: () => {
		object.count++;
	},
	4: () => {
		object.inner.n++;
	}
	};
</script>
