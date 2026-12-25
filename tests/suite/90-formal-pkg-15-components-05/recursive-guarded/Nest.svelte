<script>
	import Nest from './Nest.svelte';
	let { n, children } = $props();
</script>{#if n > 0}<div><Nest n={n - 1}>{n}{@render children()}</Nest></div>{:else}{@render children()}{/if}