<script>
	import { getContext } from 'svelte';
	export let n = 0;
	const label = getContext('label');
</script>

<p>{label} {n}</p>
