<svelte:head><style>a {}</style></svelte:head>
<div><style server lang="x">{}</style><p><style>b {}</style></p></div>
{#each [1] as i}<style>{i}</style>{/each}
{#snippet s()}<style></style>{/snippet}
{@render s()}
<p>a</p>

<style>
	p { color: red; }
</style>
