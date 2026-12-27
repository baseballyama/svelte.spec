<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('3' ?? ''));
	}
	export function value() {
		return m;
	}
	onMount(() => {
		log('two mount');
		return () => log('two unmount');
	});
	onDestroy(() => log('two gone'));
</script>
<u>{m}</u>
