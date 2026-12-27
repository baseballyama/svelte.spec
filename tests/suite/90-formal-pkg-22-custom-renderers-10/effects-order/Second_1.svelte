<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	let { m = $bindable('d') } = $props();
	$effect(() => {
		const value = m;
		log('secondfx', value);
		return () => log('secondfx off', value);
	});
	$effect.pre(() => {
		const value = m;
		log('secondpre', value);
		return () => log('secondpre off', value);
	});
	onMount(() => {
		log('second mount');
		return () => log('second unmount');
	});
	onDestroy(() => log('second gone'));
</script>
{m}
