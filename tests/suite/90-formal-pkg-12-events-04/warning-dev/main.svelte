<script>
	import { log, fail, error, fire, Thing } from './lib.js';

	let s0 = $state(0);
	let s1 = $state(undefined);
	let s2 = $state(undefined);
	s1 = () => log('called', undefined);

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"fire(3, 'click')": () => fire(3, 'click'),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"fire(4, 'click')": () => fire(4, 'click'),
		"fire(4, 'ping')": () => fire(4, 'ping'),
		"fire(5, 'click')": () => fire(5, 'click'),
		"fire(5, 'ping')": () => fire(5, 'ping'),
		"fire(1, 'ping')": () => fire(1, 'ping')
	};
</script>

<div data-n="0" onclick={s1()} onping={new Thing()}></div>
<div data-n="1" onclick={s2 = undefined} onping={s0++}></div>
<div data-n="2" onclick={(1, (s2 = null))} onping={(1, undefined)}></div>
<div data-n="3" onclick={s1() ? null : undefined} onping={s1``}></div>
<div data-n="4" onclick={s2 = () => log('assigned', undefined)} onping={log('returned', s1)}></div>
<div data-n="5" onclick={fail(error('evaluation'))} onping={s0 ? fail(error('conditional')) : undefined}></div>
