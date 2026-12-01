<svelte:options customElement="ce-t-slot-children-comment" />

<script>
	let { children } = $props();
</script>

<p>{children ? 'has' : 'none'}</p>
<slot />
