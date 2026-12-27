<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	let { k = $bindable('d'), own = $bindable('own') } = $props();
	onMount(() => {
		log('deep mount');
		return () => log('deep unmount');
	});
</script>
<i>{k}{own}</i>
