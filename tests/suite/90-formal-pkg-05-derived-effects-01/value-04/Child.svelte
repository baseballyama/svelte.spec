<script>
	let s0 = $state(1);
	let s1 = $state(2);
	let s2 = $state(3);
	const d0 = $derived(10 + s0 + s1 + s2);
	const d1 = $derived(20 + s1);
	export { d0, d1 as value1 };
	export function set(i, v) {
		if (i === 0) s0 = v;
		if (i === 1) s1 = v;
		if (i === 2) s2 = v;
	}
	export function assign(j, v) {
	}
</script>
