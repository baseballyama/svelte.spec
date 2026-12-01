<svelte:options css="injected" />

<script>
	let { n } = $props();
</script>

<p>{n}</p>

<style>
p { color: red; }
</style>
