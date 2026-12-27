<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	import Deep_4 from './Deep_4.svelte';
	let { m = $bindable('d') } = $props();
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function value() {
		return m;
	}
	$effect(() => {
		const value = m;
		log('one', value);
		return () => log('one off', value);
	});
</script>
<b>{m}</b><Deep_4 bind:k={m} />
