<svelte:options customElement={{ tag: 'ce-t-boolean-inference-snippet-shadow', props: { x: {} } }} />

<script module>
	let x = false;
</script>

<script>
	let { ...rest } = $props();
	let n = $state(1);
</script>

{#snippet x()}<i>{n}</i>{/snippet}
<p>{JSON.stringify(rest.x)}</p>{@render x()}
