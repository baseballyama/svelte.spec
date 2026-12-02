<script>
	let condition = $state(false);
	let html = $derived(condition ? '<meta name="spec-html" content="a">' : '<meta name="spec-html" content="b">');
</script>

<svelte:head>
	{#if condition}
		<title>woo</title>
	{:else}
		<meta name="spec-else" />
	{/if}
	{@html html}
	<style>body { color: green; }</style>
</svelte:head>
<button onclick={() => (condition = !condition)}>toggle</button>
