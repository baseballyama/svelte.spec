<script>
	let { value = $bindable() } = $props();
	const key_b = "b";
	$effect(() => { console.log([1, value.a.b.m ?? 'undefined']); });

	export const ops = { 0: () => { value.a["b"].m = 1; }, 1: () => { value.a[key_b].m++; } };
	export const now = () => value.a.b.m;
</script>
