<svelte:options customElement={{ tag: 'ce-t-reflect-inner', props: { value: { reflect: true } } }} />

<script>
	export let value;
</script>

{value}
