<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	import Deep_4 from './Deep_4.svelte';
	export let m = 'd';
	let ref = '';
	export function bump() {
		m = ((m ?? '') + ('1' ?? ''));
	}
	export function deep() {
		return ref?.bump();
	}
	$: log('one', m);
</script>
<b>{m}</b><Deep_4 bind:k={() => ((m ?? '') + ('>' ?? '')), (v) => (m = (('?' ?? '') + (v ?? '')))} bind:this={ref} />
