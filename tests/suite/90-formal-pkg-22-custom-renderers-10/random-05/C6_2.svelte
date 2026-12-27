<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S6');
	log('log21', w);
	log('log22', a);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{#if w}<i title={((a ?? '') + ('c' ?? ''))} {@attach attachment('att23', w)}>{b}</i>{b}{/if}<div><div title={a}>{w}</div></div>
