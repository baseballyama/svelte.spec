<svelte:options
	customElement={{
		tag: 'ce-t-config-scope-snippet',
		extend: (C) =>
			class extends C {
				static seen = [typeof independent, typeof dependent];
			}
	}}
/>

<script>
	let { name } = $props();
</script>

{#snippet independent()}<i>a</i>{/snippet}
{#snippet dependent()}<b>{name}</b>{/snippet}

{@render independent()}
{@render dependent()}
