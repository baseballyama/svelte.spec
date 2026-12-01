<svelte:options customRenderer="./renderer.js" />
<script>import Dom from './Dom.svelte';</script>
<svelte:boundary>
	<Dom />
	{#snippet failed(error)}<caught>{error.message}</caught>{/snippet}
</svelte:boundary>
