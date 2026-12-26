<script>
	let { s = 1 } = $props();
</script>

{#if s}<td></td>{:else}<tr></tr>{/if}
{#each [s] as v (v)}<tbody></tbody>{/each}
{#key s}<li></li>{/key}
{#await s}<dt></dt>{:then}<dd></dd>{:catch}<th></th>{/await}
<svelte:boundary><td></td></svelte:boundary>
