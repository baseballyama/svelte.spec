<script>
	import First from './First.svelte';
	import Second from './Second.svelte';
	let { v } = $props();
</script>

<First {v} /><Second {v} /><svelte:head><title>root</title><meta name="root" content={v('a')} /></svelte:head>
