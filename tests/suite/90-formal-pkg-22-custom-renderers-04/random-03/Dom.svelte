<script>
	let { p, children } = $props();
</script>
<p>{p}</p>{@render children?.()}
<style>p { a: b }</style>
