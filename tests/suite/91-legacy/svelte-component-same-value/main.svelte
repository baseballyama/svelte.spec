<script>
	import A from './A.svelte';
	let current = A;
</script>

<svelte:component this={current} />
<button on:click={() => (current = A)}>same</button>
