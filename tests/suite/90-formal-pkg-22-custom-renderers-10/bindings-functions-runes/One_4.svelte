<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	import Deep_4 from './Deep_4.svelte';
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
<b>{m}</b><Deep_4 bind:k={() => ((m ?? '') + ('>' ?? '')), (v) => (m = (('?' ?? '') + (v ?? '')))} bind:this={ref} />
