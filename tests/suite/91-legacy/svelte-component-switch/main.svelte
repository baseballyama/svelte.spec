<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let current = A;
</script>

<svelte:component this={current} label="x" />
<button on:click={() => (current = current === A ? B : A)}>swap</button>
<button on:click={() => (current = null)}>none</button>
