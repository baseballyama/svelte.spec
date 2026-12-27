<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	let { m = $bindable('d'), ...rest } = $props();
	onMount(() => {
		log('one mount');
		return () => log('one unmount');
	});
</script>
<p title={m} {...rest}>{m}</p>
