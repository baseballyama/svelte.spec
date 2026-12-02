<svelte:options customElement={{ tag: 'ce-t-prop-object-identity', props: { obj: { type: 'Object' }, list: { type: 'Array' } } }} />

<script>
	let { obj, list } = $props();

	export function get() {
		return { obj, list };
	}
</script>

<p>{obj?.a} {list?.length}</p>
