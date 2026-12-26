<script>
	import C19 from './C19.svelte';
	let { value, x, y, a, b, c } = $props();
	const initial = value;
	console.log('init C18 ' + initial);
	$effect.pre(() => {
		console.log(`run p18 ${initial} ${y}`);
		return () => console.log(`off p18 ${initial}`);
	});
	$effect(() => {
		console.log(`run e18 ${initial} ${(b > 1)}`);
		return () => console.log(`off e18 ${initial}`);
	});
	$effect(() => {
		console.log(`run g18 ${initial} ${b}`);
		return () => console.log(`off g18 ${initial}`);
	});
</script>

<C19 value={b} {x} {a} {b} /><u>{c}</u>
