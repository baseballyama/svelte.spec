<script>
	import { log, fire } from './lib.js';

	let s0 = $state(() => undefined);
	s0 = () => log('state handler', undefined);

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(1, '')": () => fire(1, ''),
		"fire(2, '')": () => fire(2, ''),
		"(s0 = undefined)": () => (s0 = undefined)
	};
</script>

<div data-n="0">
	<svelte:element this="div" data-n="1" id="y" on={s0} onclick={() => log('click', undefined)} onclickcapture={() => log('click capture', undefined)} onping={() => log('ping', undefined)} oncapture={() => log('empty capture', undefined)}></svelte:element>
</div>
<svelte:element this="div" data-n="2" on="text"></svelte:element>
