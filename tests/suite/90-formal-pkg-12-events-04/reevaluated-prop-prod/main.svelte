<script>
	import Child from './Child.svelte';
	import { log, fire } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	s0 = () => log('a', undefined);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = () => log('b', undefined))": () => (s0 = () => log('b', undefined)),
		"(s1 = () => log('c', undefined))": () => (s1 = () => log('c', undefined)),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s0 = () => log('d', undefined))": () => (s0 = () => log('d', undefined))
	};
</script>

<Child {s0} {s1} />
