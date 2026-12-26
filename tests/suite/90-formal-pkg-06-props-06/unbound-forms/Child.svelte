<script>
	let { value = $bindable() } = $props();
	const key_n = "n";
	$effect(() => { console.log([1, value.a.n ?? 'undefined']); });
	$effect(() => { console.log([3, value.a.m ?? 'undefined']); });

	export const ops = { 0: () => { value.a.m ??= 7; }, 1: () => { value.a[key_n] &&= 8; }, 2: () => { value.a.n--; }, 3: () => { ++value.a.n; } };
	export const now = () => value.a.n;
</script>
