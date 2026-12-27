<svelte:options runes={false} />
<script>
	import { log } from './record.js';
	import Deep_2 from './Deep_2.svelte';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function value() {
		return m;
	}
	$: log('one', m);
</script>
<b>{m}</b><Deep_2 bind:k={m} />
