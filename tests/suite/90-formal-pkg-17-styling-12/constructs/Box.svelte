<script>
	let { on, children, more } = $props();
</script>

<div>{#if on}{@render children()}{/if}</div>{#if !on}{@render more()}{/if}
