<svelte:options customElement={{ tag: 'ce-t-boolean-inference-var-twice', props: { p: {}, q: {} } }} />

<script>
	let { ...rest } = $props();
	var p = 1;
	var p = false;
	var q = false;
	var q = 1;
</script>

<p>{JSON.stringify([rest.p, rest.q, p, q])}</p>
