<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import Deep_1 from './Deep_1.svelte';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function value() {
		return m;
	}
	$: log('one', m);
</script>
<b>{m}</b><Deep_1 bind:k={m} />
