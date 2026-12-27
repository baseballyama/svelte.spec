<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('2' ?? ''));
	}
	export function value() {
		return m;
	}
	onDestroy(() => log('two gone'));
</script>
<u>{m}</u>
