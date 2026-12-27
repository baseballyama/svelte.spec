<script>
	let { v = $bindable(), w = $bindable(), x = $bindable(), y = $bindable() } = $props();
	export const refs = () => ({ v, w, x, y });
	export const ops = {
	0: () => {
		v.count += 1;
	},
	1: () => {
		w.n += 1;
	},
	2: () => {
		y[0] += 1;
	}
	};
</script>
