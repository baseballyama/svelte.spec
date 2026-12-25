<script>
	import { log, fail, error, fire } from './lib.js';

	let s0 = $state(1);
	let s1 = $state(1);
	let s2 = $state(0);
	let d0 = $derived(log('derived', s0));
	$effect(() => {
		s2 ? fire(0, 'click') : undefined;
		log('effect', s1);
	});

	export const steps = {
		"(s2 = 1)": () => (s2 = 1),
		"(s0 = 2)": () => (s0 = 2),
		"(s1 = 2)": () => (s1 = 2)
	};
</script>

<div data-n="0" onclick={() => ((log('outer', d0), fire(1, 'ping'), log('tracking', $effect.tracking())))}></div>
<div data-n="1" onping={() => ((log('inner', d0), log('tracking', $effect.tracking()), fail(error('inner'))))}></div>
