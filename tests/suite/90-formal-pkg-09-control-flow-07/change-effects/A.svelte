<script>
	import B from './B.svelte';
	let { value, k, x, y } = $props();
	const initial = value;
	console.log('init A ' + initial);
	$effect.pre(() => {
		console.log(`run preA ${initial} ${x}`);
		return () => console.log(`off preA ${initial}`);
	});
	$effect(() => {
		console.log(`run effA ${initial} ${y}`);
		return () => console.log(`off effA ${initial}`);
	});
</script>

<em title={y}>{initial}</em><B value={initial} {x} {y} />
