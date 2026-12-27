<svelte:options runes={false} />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	export let q = 'd';
	onMount(() => {
		log('in mount');
		return () => log('in unmount');
	});
</script>
<in>{q}</in>
