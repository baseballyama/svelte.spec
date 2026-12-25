<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svelte:head><svelte:element this={tag}><title class="a">a</title></svelte:element></svelte:head>
