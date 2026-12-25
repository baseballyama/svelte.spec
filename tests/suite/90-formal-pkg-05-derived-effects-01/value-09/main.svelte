<script>
	let s0 = $state(1);
	let s1 = $state(2);
	const d0 = $derived(10 + s0);
	let d1 = $derived(20 + d0);
	const d2 = $derived(30 + s1);
	const d3 = $derived(40 + s1 + d1);
	export { d0 as value0, d1, d2 as value2, d3 };
	export function set(i, v) {
		if (i === 0) s0 = v;
		if (i === 1) s1 = v;
	}
	export function assign(j, v) {
		if (j === 1) d1 = v;
	}
</script>
