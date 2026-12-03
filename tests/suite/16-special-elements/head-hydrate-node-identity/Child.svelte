<script>
	import Inner from './Inner.svelte';
	let n = $state(0);
</script>

<svelte:head>
	<meta name="spec-identity" content={String(n)} />
	{#if n < 5}<link rel="spec-identity-block" href={'#' + n} />{/if}
</svelte:head>
<Inner {n} />
<button onclick={() => n++}>{n}</button>
