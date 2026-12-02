<script>
	import A from './A.svelte';
	let values = [false, 0, '', null, undefined];
	let c = null;
</script>

{#each values as v}<svelte:component this={v} />{/each}
<svelte:component this={c} />
<button on:click={() => (c = c ? null : A)}>toggle</button>
