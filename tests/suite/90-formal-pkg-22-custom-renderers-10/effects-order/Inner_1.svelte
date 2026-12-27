<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	let { k = $bindable('d') } = $props();
	$effect.pre(() => {
		const value = k;
		log('innerpre', value);
		return () => log('innerpre off', value);
	});
	$effect(() => {
		const value = k;
		log('innerfx', value);
		return () => log('innerfx off', value);
	});
	onDestroy(() => log('inner gone'));
</script>
{k}
