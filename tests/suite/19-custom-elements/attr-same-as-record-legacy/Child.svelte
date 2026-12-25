<svelte:options
	customElement={{
		tag: 'ce-t-same-record-legacy',
		props: { n: { type: 'Number', reflect: true } }
	}}
/>

<script>
	export let n;
	export function assign(value) {
		n = value;
	}
</script>

<p>{n}</p>
