<svelte:options
	customElement={{
		tag: 'ce-t-reflect-aria',
		props: {
			expanded: { reflect: true, type: 'Boolean', attribute: 'aria-expanded' }
		}
	}}
/>

<script>
	export let expanded = false;
</script>

<button on:click={() => (expanded = !expanded)}>Toggle</button>
