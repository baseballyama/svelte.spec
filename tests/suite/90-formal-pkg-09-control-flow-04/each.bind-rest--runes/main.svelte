<script>
	import Child from './Child.svelte';
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#each list as { a, ...rest }}<Child bind:x={rest.b} />{/each}
{#each [[1, 2, [3]]] as [first, ...[second, third]]}<Child bind:x={third[0].c} /><Child bind:x={first.c} />{#each [1] as n}{#if n}<p bind:this={second.d}></p>{/if}{/each}{/each}
{#each [{ a: [1] }] as { a: [...{ length }] = [] }}<Child bind:x={(length).a.b} />{/each}
