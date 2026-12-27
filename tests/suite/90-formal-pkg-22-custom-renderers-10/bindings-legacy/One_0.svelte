<svelte:options runes={false} />
<script>
	import { log } from './record.js';
	import Deep_0 from './Deep_0.svelte';
	export let m = 'd';
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function value() {
		return m;
	}
	$: log('one', m);
</script>
<b>{m}</b><Deep_0 bind:k={m} />
