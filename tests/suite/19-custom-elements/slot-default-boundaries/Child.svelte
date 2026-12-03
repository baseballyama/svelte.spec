<svelte:options customElement="ce-t-slot-boundaries" />

<script>
	let { children } = $props();
</script>

<p>{children ? 'children' : 'none'}</p>
<slot /><slot name="a" />
