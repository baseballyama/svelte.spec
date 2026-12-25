<script>
	import Child from './Child.svelte';
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

<input bind:value={async function () { return await f(v); }, async function (x) { v = await f(x); }} />
<input bind:value={() => v, (x) => { const g = async () => { v = await f(x); }; g(); }} />
<Child bind:x={() => v, (x) => { ({ async m() { v = await f(x); } }).m(); }} />
<input bind:value={o[(async () => await f(v))]} />
