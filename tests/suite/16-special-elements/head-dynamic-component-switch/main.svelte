<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let x = true;
</script>

<svelte:component this={x ? A : B} />
<button on:click={() => (x = !x)}>switch</button>
