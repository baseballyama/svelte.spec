<svelte:options customRenderer="./renderer.js" />
<script>let { promise } = $props();</script>
<svelte:boundary>
	<v>{await promise}</v>
	{#snippet pending()}<loading></loading>{/snippet}
</svelte:boundary>
