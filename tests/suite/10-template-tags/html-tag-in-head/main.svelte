<script>
	import Nested from './Nested.svelte';
	let condition = $state(false);
	const foo = '<meta name="foo" content="foo">';
	const bar = '<meta name="bar" content="bar">';
</script>

<button onclick={() => (condition = !condition)}>switch</button>
<svelte:head>
	{#if condition}
		{@html foo}
	{:else}
		{@html bar}
	{/if}
	<meta name="main" content="main" />
</svelte:head>
<Nested />
