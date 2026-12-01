<svelte:options customElement="ce-t-slot-children-falsy" />

<script>
	let { children } = $props();
</script>

<p>{typeof children}</p>
<slot />
