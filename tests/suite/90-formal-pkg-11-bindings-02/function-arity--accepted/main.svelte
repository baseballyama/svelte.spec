<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input bind:value={() => v, (x) => (v = x)} />
<Child bind:x={() => v, f} />
<p bind:this={null, (x) => (el = x)}></p>
<input bind:value={() => (v, w), (x) => (v = x)} />
