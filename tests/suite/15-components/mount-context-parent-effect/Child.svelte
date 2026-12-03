<script>
	import { getContext } from 'svelte';
	let { label } = $props();
</script>

<p>{label} {getContext('k')}</p>
