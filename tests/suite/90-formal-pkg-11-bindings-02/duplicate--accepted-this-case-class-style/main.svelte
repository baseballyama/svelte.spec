<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input bind:this={el} bind:this={o.a} bind:this={o.b.c} />
<input bind:value={v} VALUE="a" class:value={w} style:value={w} />
<input class:value={w} style:value={w} Value="a" bind:value={v} />
<Child bind:x={v} bind:X={w} />
