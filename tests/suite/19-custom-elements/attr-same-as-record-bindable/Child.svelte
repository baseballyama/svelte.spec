<svelte:options
	customElement={{
		tag: 'ce-t-same-record-bindable',
		props: { n: { type: 'Number', reflect: true } }
	}}
/>

<script>
	let { n = $bindable() } = $props();
	export function assign(value) {
		n = value;
	}
</script>

<p>{n}</p>
