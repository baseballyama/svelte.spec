<svelte:options runes={false} />

<script>
	export let action;
	const list = [() => {}];
</script>

{#each list as action}
	<div use:action></div>
{/each}

{#snippet row(action)}
	<div use:action></div>
{/snippet}
{@render row(list[0])}
