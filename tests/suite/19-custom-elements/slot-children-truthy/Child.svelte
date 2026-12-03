<svelte:options customElement="ce-t-slot-children-truthy" />

<script>
	let { children } = $props();
</script>

<p>{children === globalThis.__ceStoredChildren}</p>
<slot />
