<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	export let k = 'd';
	export function bump() {
		k = ((k ?? '') + ('2' ?? ''));
	}
	onDestroy(() => log('deep gone'));
</script>
<i>{k}</i>
