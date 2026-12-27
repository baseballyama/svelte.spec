<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { action, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act12 = action('act12');
	const act13 = action('act13');
	const act14 = action('act14');
	let s = $state('S4');
	$effect(() => {
		const value = s;
		log('user9', value);
		return () => log('user9 off', value);
	});
	log('log10', b);
	$effect(() => {
		const value = ((a ?? '') + ('c' ?? ''));
		log('user11', value);
		return () => log('user11 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{((s ?? '') + (a ?? ''))}<i use:act12={s}><div title={((s ?? '') + (s ?? ''))} use:act13={((w ?? '') + ('c' ?? ''))}><b title={a} use:act14={b}></b></div></i>
