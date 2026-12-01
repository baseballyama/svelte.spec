<script>
	let { children } = $props();
</script>

<slot />
{@render children?.()}
{$$slots.default}
