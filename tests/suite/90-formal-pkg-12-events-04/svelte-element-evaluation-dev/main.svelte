<script>
	import { log, fire } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(1);
	let d0 = $derived(s1 ? s0 : () => log('other', undefined));
	s0 = () => log('first', undefined);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = () => log('second', undefined))": () => (s0 = () => log('second', undefined)),
		"(s1 = 0)": () => (s1 = 0),
		"(s0 = null)": () => (s0 = null),
		"(s0 = () => log('third', undefined))": () => (s0 = () => log('third', undefined)),
		"(s1 = 1)": () => (s1 = 1)
	};
</script>

<svelte:element this="div" data-n="0" onclick={log('click evaluated', s0)} onpingcapture={s0}></svelte:element>
<svelte:element this="div" data-n="1" onping={log('ping evaluated', d0)}></svelte:element>
