<script>
	let { named, ...rest } = $props();
	const key = 'count';
	export const refs = () => ({ named, key });
	export const ops = {
	0: () => {
		rest.object.count += 1;
	},
	1: () => {
		rest.object.inner.n = 4;
	},
	2: () => {
		rest['object'][key] = 5;
	},
	3: () => {
		named.count += 1;
	},
	4: () => {
		rest.object.count++;
	},
	5: () => {
		--rest.object.inner.n;
	},
	6: () => {
		named.count++;
	}
	};
</script>
