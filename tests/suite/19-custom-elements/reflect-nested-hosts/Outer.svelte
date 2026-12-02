<svelte:options customElement={{ tag: 'ce-t-reflect-outer', props: { red: { reflect: true, type: 'Boolean' } } }} />

<script>
	import './Widget.svelte';
	export let red;
</script>

<button on:click={() => (red = false)}>off</button>
<ce-t-reflect-widget {red} white></ce-t-reflect-widget>
