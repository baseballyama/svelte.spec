<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svelte:element this={tag} />
<svelte:element this="{tag}" />
<svelte:element this='{"div"}' />
<svelte:element this={`h${1}`} />
