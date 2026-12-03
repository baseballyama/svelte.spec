<svelte:options customElement={{ tag: 'ce-x-ow-001', props: { foo: { reflect: true, type: 'String' } } }} />

<script>
	let { foo = "fb" } = $props();
	export function assign(v) {
		foo = v;
	}
</script>

<i>{typeof foo}:{String(foo)}</i>
