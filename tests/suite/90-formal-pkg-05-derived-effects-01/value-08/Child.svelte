<script>
	let s0 = $state(1);
	let s1 = $state(2);
	let d0 = $derived(10 + s0);
	const d1 = $derived(20 + s1);
	let d2 = $derived(30 + s0 + d0);
	export { d0, d1 as value1, d2 as value2 };
	export function set(i, v) {
		if (i === 0) s0 = v;
		if (i === 1) s1 = v;
	}
	export function assign(j, v) {
		if (j === 0) d0 = v;
		if (j === 2) d2 = v;
	}
</script>
