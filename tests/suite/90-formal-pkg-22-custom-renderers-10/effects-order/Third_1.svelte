<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	onMount(() => {
		log('third mount');
		return () => log('third unmount');
	});
	onDestroy(() => log('third gone'));
</script>
end
