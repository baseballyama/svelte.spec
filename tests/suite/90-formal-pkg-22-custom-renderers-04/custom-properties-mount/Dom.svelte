<script>
	let { p, children } = $props();
</script>
<p>{@render children?.()}</p>
<style>p { x: z }</style>
