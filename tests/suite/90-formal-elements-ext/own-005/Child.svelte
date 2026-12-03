<svelte:options customElement={{ tag: 'ce-x-ow-005', props: { foo: { reflect: true, type: 'Number' } } }} />

<script>
	let { foo = 3 } = $props();
	export function assign(v) {
		foo = v;
	}
</script>

<i>{typeof foo}:{String(foo)}</i>
