<script>
	import { log, fail, error, fire } from './lib.js';

	let s0 = $state(1);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s0 = 0)": () => (s0 = 0)
	};
</script>

<div data-n="0" onclick={s0 ? fail(error('evaluation')) : () => log('handler', undefined)} onping={(fail(error('first')), 'x')}></div>
