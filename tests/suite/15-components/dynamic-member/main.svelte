<script>
	import A from './A.svelte';
	import B from './B.svelte';

	const registry = $state({ current: A });
</script>

<button onclick={() => (registry.current = B)}>swap</button>
<registry.current />
