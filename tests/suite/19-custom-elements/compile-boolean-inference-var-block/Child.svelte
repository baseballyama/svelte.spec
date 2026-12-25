<svelte:options customElement={{ tag: 'ce-t-boolean-inference-var-block', props: { p: {} } }} />

<script>
	let { ...rest } = $props();
	if (true) {
		var p = false;
	}
</script>

<p>{JSON.stringify([rest.p, p])}</p>
