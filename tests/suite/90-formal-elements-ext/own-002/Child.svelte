<svelte:options customElement={{ tag: 'ce-x-ow-002', props: { foo: { reflect: true, type: 'Boolean' } } }} />

<script>
	let { foo = true } = $props();
	export function assign(v) {
		foo = v;
	}
</script>

<i>{typeof foo}:{String(foo)}</i>
