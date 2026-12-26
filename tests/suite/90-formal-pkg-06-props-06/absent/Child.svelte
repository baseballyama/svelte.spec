<script>
	let { value = $bindable({ a: { n: 1 }, b: 1 }) } = $props();
	const key_n = "n";
	$effect(() => { console.log([0, value.a.n ?? 'undefined']); });

	export const ops = { 0: () => { value.a.n = 2; }, 1: () => { value.a["n"]++; }, 2: () => { value.a[key_n] += 5; }, 3: () => { value.a.n = 8; }, 4: () => { value.b = 3; }, 5: () => { value.a = { n: 20 }; } };
	export const now = () => value.a.n;
</script>
