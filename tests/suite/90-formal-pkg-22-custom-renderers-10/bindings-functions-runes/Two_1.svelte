<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	let { m = $bindable('d') } = $props();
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
