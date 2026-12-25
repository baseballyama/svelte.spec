<script>
	let s0 = $state(1);
	let s1 = $state(2);
	const d0 = $derived(10 + s1);
	const d1 = $derived(20 + s0 + s1);
	export { d0 as value0, d1 };
	export function set(i, v) {
		if (i === 0) s0 = v;
		if (i === 1) s1 = v;
	}
	export function assign(j, v) {
	}
</script>
