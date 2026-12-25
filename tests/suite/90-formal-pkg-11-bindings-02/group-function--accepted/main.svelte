<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input type="radio" value="a" bind:group={v} />
<input type="radio" value="a" bind:group={o.a} />
<Child bind:Group={() => v, (x) => (v = x)} bind:group={(o.b).c} />
