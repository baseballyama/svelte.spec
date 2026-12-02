<svelte:options customElement={{ tag: 'ce-t-undeclared-legacy', props: { listed: { type: 'Number', reflect: true } } }} />

<script>
	export let declared = 'd';
</script>

<p>{declared} {$$props.listed} {$$restProps.listed}</p>
