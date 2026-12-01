<script>
	let { children } = $props();
</script>

<p>{typeof children}:{#if typeof children === 'function'}{@render children()}{:else}{children}{/if}</p>
