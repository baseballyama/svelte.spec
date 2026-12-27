<svelte:options runes={true} />
<script>
	import { log } from './record.js';
	import Deep_0 from './Deep_0.svelte';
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
<b>{m}</b><Deep_0 bind:k={m} />
