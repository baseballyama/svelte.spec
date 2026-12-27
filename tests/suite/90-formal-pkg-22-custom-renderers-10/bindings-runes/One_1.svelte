<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import Deep_1 from './Deep_1.svelte';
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
<b>{m}</b><Deep_1 bind:k={m} />
