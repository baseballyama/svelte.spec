<script>
	import { setContext } from 'svelte';
	let { children, extra } = $props();
	setContext('k', 'foo');
</script>

{@render children()}
{@render extra()}
