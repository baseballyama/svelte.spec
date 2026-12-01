<script>
	import HeadChild from './HeadChild.svelte';
	let show = $state(true);
</script>

<svelte:head>
	{#if show}
		<meta name="spec-if" content="yes" />
	{:else}
		<meta name="spec-else" content="no" />
	{/if}
	{@html '<meta name="spec-html" content="html">'}
	<HeadChild />
</svelte:head>
<button onclick={() => (show = !show)}>toggle</button>
