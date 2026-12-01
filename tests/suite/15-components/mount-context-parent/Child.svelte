<script>
	import { getContext, hasContext } from 'svelte';
	let { label } = $props();
</script>

<p>{label} {hasContext('k')} {getContext('k') ?? ''}</p>
