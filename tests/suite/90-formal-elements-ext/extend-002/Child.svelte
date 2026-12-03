<svelte:options customElement={{ tag: 'ce-x-ex-002', props: { p: {} }, extend: (C) => class extends C { static formAssociated = true; m() { return 'm'; } } }} />

<script>
	let { p } = $props();
	let i;
	export function text() {
		return i.textContent;
	}
</script>

<i bind:this={i}>{p}</i>
