<script>
	import Child from './Child.svelte';
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#each list as { a, ...rest }}{#each rest.b as rest}<Child bind:x={rest} /><Child bind:x={rest.a} />{/each}{#if a}<Child bind:x={list[rest].a} />{/if}{/each}
{#each list as { b: [, ...rest] }}{rest}<Child bind:x={v} />{/each}
<!-- svelte-ignore bind_invalid_each_rest -->
{#each [[1]] as [...rest]}<Child bind:rest />{/each}
{#each [[1]] as [...rest]}
	<!-- svelte-ignore bind_invalid_each_rest -->
	<Child bind:x={rest[0]} />
{/each}
