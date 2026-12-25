<script>
	import Child from './Child.svelte';
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

<Child bind:x={() => v, async (x) => { if (x) { v = await f(x); } }} />
