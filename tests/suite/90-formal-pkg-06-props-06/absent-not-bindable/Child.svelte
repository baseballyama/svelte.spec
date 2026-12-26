<script>
	let { value = { a: { n: 1 }, b: 1 } } = $props();
	$effect(() => { console.log([0, value.a.n ?? 'undefined']); });

	export const ops = { 0: () => { value.a.n = 2; }, 1: () => { value.a.n++; } };
	export const now = () => value.a.n;
</script>
