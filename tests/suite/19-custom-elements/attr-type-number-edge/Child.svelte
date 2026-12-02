<svelte:options customElement={{ tag: 'ce-t-number-edge', props: { n: { type: 'Number' } } }} />

<script>
	let { n = 'fallback' } = $props();
</script>

<p>{typeof n} {Object.is(n, -0) ? '-0' : String(n)}</p>
