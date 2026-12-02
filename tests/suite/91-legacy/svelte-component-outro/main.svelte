<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let current = A;
</script>

<svelte:component this={current} />
<button on:click={() => (current = B)}>swap</button>
