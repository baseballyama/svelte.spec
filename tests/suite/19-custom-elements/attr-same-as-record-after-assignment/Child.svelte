<svelte:options
	customElement={{
		tag: 'ce-t-same-record-runes',
		props: { n: { type: 'Number', reflect: true } }
	}}
/>

<script>
	let { n } = $props();
	export function assign(value) {
		n = value;
	}
</script>

<p>{n}</p>
