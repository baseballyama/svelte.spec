<script>
	import Child from './Child.svelte';
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#each list as item}<button onclick={() => (item.a = 1)}>a</button><button onclick={() => item.b[0]++}>b</button><Child bind:x={item.a} /><p bind:this={item.c}></p>{/each}
{#each (x = 1, list) as x}{x.a}{:else}<Child bind:x />{/each}
<Child bind:x />
