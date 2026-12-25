<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

{#each [1] as item}<input bind:value={item} />{/each}
{#each [o] as { a, b: [c] }}<input bind:value={a} /><Child bind:c />{/each}
{#if v}{@const c = k}<input bind:value={c.a} />{/if}
