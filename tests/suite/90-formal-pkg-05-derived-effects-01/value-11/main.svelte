<script>
	let s0 = $state(1);
	let s1 = $state(2);
	let s2 = $state(3);
	const d0 = $derived(10 + s2);
	let d1 = $derived(20 + s1);
	let d2 = $derived(30 + s0 + s1 + d0);
	export { d0, d1, d2 };
	export function set(i, v) {
		if (i === 0) s0 = v;
		if (i === 1) s1 = v;
		if (i === 2) s2 = v;
	}
	export function assign(j, v) {
		if (j === 1) d1 = v;
		if (j === 2) d2 = v;
	}
</script>
