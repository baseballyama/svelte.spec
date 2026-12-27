<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	import Deep_3 from './Deep_3.svelte';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function value() {
		return m;
	}
	$: log('one', m);
</script>
<b>{m}</b><Deep_3 bind:k={m} />
