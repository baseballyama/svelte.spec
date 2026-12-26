<script>
	import C7 from './C7.svelte';
	let { s } = $props();
</script>

<C7 {s} />
{#if s.v1}
	<meta name="n62" />
{:else}
	<meta name="n63" />
	<meta name="n64" />
{/if}
