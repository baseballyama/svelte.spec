<script>
	let p = $state(Promise.resolve(1));
	let tag = $state('div');
</script>

{#if false}a{:else if false}b{:else}{const v = 'else'}<i>{v}</i>{/if}
{#each [] as x}{x}{:else}{const v = 'each-else'}<i>{v}</i>{/each}
{#await p}{const v = 'pending'}<i>{v}</i>{:then r}{const v = 'then' + r}<i>{v}</i>{:catch e}{const v = 'catch'}<i>{v}</i>{/await}
<svelte:boundary>{const v = 'boundary'}<i>{v}</i></svelte:boundary>
<svelte:element this={tag}>{const v = 'element'}<i>{v}</i></svelte:element>
<svelte:head>{const v = 'head'}<meta name="d" content={v} /></svelte:head>
