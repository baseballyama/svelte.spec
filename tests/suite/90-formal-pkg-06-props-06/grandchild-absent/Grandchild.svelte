<script>
	let { value = $bindable() } = $props();
	$effect(() => { console.log([1, value.a.n ?? 'undefined']); });

	export const ops = { 0: () => { value.a.n = 2; }, 1: () => { value.a["n"]++; } };
	export const now = () => value.a.n;
</script>
