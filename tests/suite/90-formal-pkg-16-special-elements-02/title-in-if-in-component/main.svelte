<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svelte:head><Child>{#if c}<title class="a"><!-- a -->{@html tag}</title>{/if}</Child></svelte:head>
