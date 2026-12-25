<script>
	import Child from './Child.svelte';
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

<Child bind:x={async function () { return await f(v); }, async (x) => (v = await f(x))} />
