<script>
	import { getContext } from 'svelte';
	export let n = 0;
	const c = getContext('k');
</script>

<svelte:head><title>t{n}</title></svelte:head>
<p>{n} {c}</p>
