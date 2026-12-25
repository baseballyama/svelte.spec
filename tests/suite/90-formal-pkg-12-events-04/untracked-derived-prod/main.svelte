<script>
	import { log, fire } from './lib.js';

	let s0 = $state(1);
	let s1 = $state(0);
	let s2 = $state(0);
	let s3 = $state(0);
	let d0 = $derived((log('derived', s1), (s1 ? fire(0, 'click') : undefined), s2));

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s1 = 1)": () => (s1 = 1),
		"(s0 = 2)": () => (s0 = 2),
		"(s2 = 1)": () => (s2 = 1),
		"(s0 = 3)": () => (s0 = 3),
		"log('writes', s3)": () => log('writes', s3)
	};
</script>

<div data-n="0" onclick={() => ((log('handler', s0), s3++))} onping={() => ((log('ping handler', s0), log('tracking', $effect.tracking())))}></div>
<div data-n="1" onclick={() => log('value', d0)}></div>
{log('template', s2) ? fire(0, 'ping') : undefined}
