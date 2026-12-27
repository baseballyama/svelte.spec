<svelte:options runes={true} />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	import Inner_0 from './Inner_0.svelte';
	let { m = $bindable('d') } = $props();
	onDestroy(() => log('first gone'));
	$effect(() => {
		const value = m;
		log('firstfx', value);
		return () => log('firstfx off', value);
	});
	$effect.pre(() => {
		const value = m;
		log('firstpre', value);
		return () => log('firstpre off', value);
	});
	log('first', m);
	onMount(() => {
		log('first mount');
		return () => log('first unmount');
	});
</script>
<p><Inner_0 k={((m ?? '') + ('i' ?? ''))} /></p>
