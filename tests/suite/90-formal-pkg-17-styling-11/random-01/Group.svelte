<svelte:options namespace="svg" />
<script>
	import Dot from './Dot.svelte';
	let { children } = $props();
</script>
<g>{@render children()}</g><Dot --e="1" />
