<script lang="ts">
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#each list, i (i as number)}{i}{/each}
{#each list, i ((i)!)}{i}{/each}
