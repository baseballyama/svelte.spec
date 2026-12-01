<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let current = $state(A);
</script>

<svelte:component this={current} />
<button onclick={() => (current = B)}>swap</button>
