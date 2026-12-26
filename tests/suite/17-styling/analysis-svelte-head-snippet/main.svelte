{#snippet s()}<p></p>{/snippet}

<svelte:head><noscript>{@render s()}</noscript></svelte:head>

<style>
	noscript p { color: red; }
	noscript { color: red; }
</style>
