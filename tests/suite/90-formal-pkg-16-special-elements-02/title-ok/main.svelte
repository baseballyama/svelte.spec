<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svelte:head>
	<title>a {tag} &amp; {c ? 1 : 2}
</title>
	{#if c}<title></title>{/if}
</svelte:head>
