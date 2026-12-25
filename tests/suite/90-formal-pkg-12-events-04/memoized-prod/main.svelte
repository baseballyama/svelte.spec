<script>
	import { log, fire } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(1);
	let s2 = $state(undefined);
	let d0 = $derived(log('derived', s1));
	s0 = () => log('handler', undefined);
	s2 = () => (s1 ? () => log('one', undefined) : () => log('zero', undefined));

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = () => log('new handler', undefined))": () => (s0 = () => log('new handler', undefined)),
		"(s1 = 0)": () => (s1 = 0),
		"(s1 = 5)": () => (s1 = 5)
	};
</script>

<div data-n="0" onclick={log('evaluated', s0)} onping={log('condition', d0) ? s0 : () => log('else', undefined)}></div>
<div data-n="1" onclick={s2``} onping={s2()}></div>
<div data-n="2" onclick={[...[s0]][0]} onping={() => (() => log('nested', undefined))()}></div>
