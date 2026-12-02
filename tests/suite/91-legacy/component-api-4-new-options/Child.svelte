<script>
	import { getContext, onDestroy } from 'svelte';
	export let n = 0;
	const label = getContext('label');
	onDestroy(() => console.log('destroyed'));
</script>

<p>{label} {n}</p>
