<svelte:options customElement="ce-t-slot-children-reconnect" />

<script>
	let { children } = $props();
</script>

<p>{children ? 'has' : 'none'}</p>
<slot />
