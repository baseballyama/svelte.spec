<script>
	import Child from './Child.svelte';
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#each list as { a, ...rest }}<Child bind:x={rest} /><Child bind:x={rest.b} /><Child bind:x={a} />{/each}
{#each [[1, 2, [3]]] as [first, ...[second, third]]}<Child bind:x={third[0].c} /><Child bind:x={first.c} />{#each [1] as n}{#if n}<Child bind:second />{/if}{/each}{/each}
{#each [{ a: [1] }] as { a: [...{ length }] = [] }}<Child bind:length />{/each}
