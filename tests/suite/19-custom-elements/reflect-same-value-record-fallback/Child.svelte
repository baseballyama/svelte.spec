<svelte:options
	customElement={{ tag: 'ce-t-reflect-record-fallback', props: { n: { type: 'Number', reflect: true } } }}
/>

<script>
	let { n = $bindable(7) } = $props();
	export function clear() {
		n = undefined;
	}
</script>

<p>{n}</p>
