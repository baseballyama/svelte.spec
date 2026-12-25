<script>
	import Child from './Child.svelte';
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#each list as item, x}{#each item.b as x}<button onclick={() => (x = 1)}>a</button><Child bind:x />{/each}{/each}
