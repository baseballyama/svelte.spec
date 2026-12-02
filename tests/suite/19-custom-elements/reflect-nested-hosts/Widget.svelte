<svelte:options customElement={{ tag: 'ce-t-reflect-widget', props: { red: { reflect: true } } }} />

<script>
	export let red = false;
</script>

<p>{red}</p>
