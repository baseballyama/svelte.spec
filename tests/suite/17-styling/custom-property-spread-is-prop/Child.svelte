<script>
	let props = $props();
</script>

<p>{Object.keys(props).join(',')}={props['--x']}</p>

<style>
	p { color: var(--x, blue); }
</style>
