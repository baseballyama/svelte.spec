<svelte:options runes={true} />
<script>
	import { log } from './record.js';
	import Deep_0 from './Deep_0.svelte';
	let { m = $bindable('d') } = $props();
	let ref = $state('');
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function deep() {
		return ref?.bump();
	}
	$effect(() => {
		const value = m;
		log('one', value);
		return () => log('one off', value);
	});
</script>
<b>{m}</b><Deep_0 bind:k={() => ((m ?? '') + ('>' ?? '')), (v) => (m = (('?' ?? '') + (v ?? '')))} bind:this={ref} />
