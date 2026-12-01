<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let list = $state([A, A]);
</script>

<button onclick={() => (list[1] = B)}>swap</button>
{#each list as Item}<Item />{/each}
