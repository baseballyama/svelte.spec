<script>
	import C1 from './C1.svelte';
	let { value, x, y, a, b } = $props();
	const initial = value;
	console.log('init C0 ' + initial);
	$effect.pre(() => {
		console.log(`run p0 ${initial} ${x}`);
		return () => console.log(`off p0 ${initial}`);
	});
	$effect(() => {
		console.log(`run e0 ${initial} ${(x || b)}`);
		return () => console.log(`off e0 ${initial}`);
	});
	$effect(() => {
		console.log(`run g0 ${initial} ${x}`);
		return () => console.log(`off g0 ${initial}`);
	});
</script>

<C1 value={a} {y} {a} {b} />
