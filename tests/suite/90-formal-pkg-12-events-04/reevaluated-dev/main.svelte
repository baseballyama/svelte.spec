<script>
	import { log, fire } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let d0 = $derived(s2 ? s0 : s1);
	s0 = () => log('a', undefined);
	s1 = () => log('b', undefined);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = () => log('c', undefined))": () => (s0 = () => log('c', undefined)),
		"(s2 = 0)": () => (s2 = 0),
		"(s1 = () => log('d', undefined))": () => (s1 = () => log('d', undefined))
	};
</script>

<div data-n="0" onclick={s0}></div>
<div data-n="1" onclick={d0} onping={d0} onpingcapture={s1}></div>
<div data-n="2" onclick={s2 ? d0 : s0} onping={s0}></div>
