<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { log, number } from './page.svelte.js';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c2 teardown'));
</script>


