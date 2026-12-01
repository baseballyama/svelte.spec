<script>
	import { setContext } from 'svelte';
	let { children } = $props();
	setContext('who', 'provider');
</script>

<div>{@render children()}</div>
