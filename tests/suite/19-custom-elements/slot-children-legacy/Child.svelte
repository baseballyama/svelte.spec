<svelte:options customElement="ce-t-slot-children-legacy" />

<script>
	export let children = undefined;
</script>

<p>{typeof children} {typeof $$props.children}</p>
<slot />
