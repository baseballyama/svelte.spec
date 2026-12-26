<script>
	let { value = $bindable() } = $props();
	const key_n = "n";
	$effect(() => { console.log([1, value.a.n ?? 'undefined']); });

	export const ops = { 0: () => { [value.a.n] = [5]; }, 1: () => { ({ x: value.a["n"] } = { x: 6 }); }, 2: () => { value.a.m ??= 7; }, 3: () => { value.a[key_n] &&= 8; }, 4: () => { value.a.n--; }, 5: () => { ++value.a.n; } };
	export const now = () => value.a.n;
</script>
