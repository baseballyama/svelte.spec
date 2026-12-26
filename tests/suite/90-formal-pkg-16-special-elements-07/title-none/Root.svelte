<script>
	import Empty from './Empty.svelte';
	let { v } = $props();
</script>

<Empty {v} /><svelte:head><title>x</title><meta name="m" content={v('a')} /></svelte:head>
