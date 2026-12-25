<script>
	import { log, fire } from './lib.js';

	export const steps = {};

	await Promise.resolve();
	let s0 = $state(undefined);
	let s1 = $state(undefined);
	s0 = () => log('a', undefined);

	Object.assign(steps, {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = () => log('b', undefined))": () => (s0 = () => log('b', undefined)),
		"(s1 = () => log('c', undefined))": () => (s1 = () => log('c', undefined)),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s0 = () => log('d', undefined))": () => (s0 = () => log('d', undefined))
	});
</script>

<div data-n="0" onclick={s0} onping={s1} onpingcapture={s0}></div>
<div data-n="1" onclick={s1 ? s0 : null} onping={s0}></div>
