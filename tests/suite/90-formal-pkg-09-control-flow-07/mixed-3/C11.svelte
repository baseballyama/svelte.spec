<script>
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	let { value, x, y, a, b, c } = $props();
	const initial = value;
	console.log('init C11 ' + initial);
	$effect.pre(() => {
		console.log(`run p11 ${initial} ${b}`);
		return () => console.log(`off p11 ${initial}`);
	});
	$effect(() => {
		console.log(`run e11 ${initial} ${!c}`);
		return () => console.log(`off e11 ${initial}`);
	});
	$effect(() => {
		console.log(`run g11 ${initial} ${a}`);
		return () => console.log(`off g11 ${initial}`);
	});
</script>

<C12 value={a} {y} {a} /><C13 value={c} {x} {c} />
