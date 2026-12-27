<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	let { m = $bindable('d') } = $props();
	export function bump() {
		m = ((m ?? '') + ('2' ?? ''));
	}
	export function value() {
		return m;
	}
	onDestroy(() => log('two gone'));
</script>
<u>{m}</u>
