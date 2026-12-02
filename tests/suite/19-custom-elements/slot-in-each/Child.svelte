<svelte:options customElement="ce-t-slot-in-each" />

<script>
	let { n = 2 } = $props();
</script>

{#each Array.from({ length: n }) as _, i}
	<div>{i}<slot /></div>
{/each}
