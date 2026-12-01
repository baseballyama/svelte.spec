<svelte:options customElement={{ tag: 'ce-t-prop-set-no-conversion', props: { n: { type: 'Number' }, list: { type: 'Array' } } }} />

<script>
	let { n, list } = $props();
</script>

<p>{typeof n} {JSON.stringify(n)} {typeof list} {JSON.stringify(list)}</p>
