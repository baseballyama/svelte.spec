<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	let { k = $bindable('d') } = $props();
	export function bump() {
		k = ((k ?? '') + ('2' ?? ''));
	}
	onDestroy(() => log('deep gone'));
</script>
<i>{k}</i>
