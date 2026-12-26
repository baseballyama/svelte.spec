<script>
	import Mid from './Mid.svelte';
	let { v } = $props();
</script>

<svelte:head><meta name="root" content={v('a')} /><Mid {v} /><meta name="end" content={v('a')} /></svelte:head>
