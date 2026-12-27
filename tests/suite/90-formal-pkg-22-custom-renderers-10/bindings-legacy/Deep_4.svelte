<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	export let k = 'd';
	export let own = 'own';
	onMount(() => {
		log('deep mount');
		return () => log('deep unmount');
	});
</script>
<i>{k}{own}</i>
