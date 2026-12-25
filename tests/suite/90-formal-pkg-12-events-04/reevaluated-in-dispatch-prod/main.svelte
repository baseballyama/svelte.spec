<script>
	import { log, fire } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(1);
	s0 = () => log('first', undefined);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping')
	};
</script>

<div data-n="0" onclick={s0} onping={log('outer evaluated', s0)}>
	<div data-n="1" onclick={() => (s0 = () => log('second', undefined))} onping={() => (s0 = () => log('third', undefined))}></div>
</div>
