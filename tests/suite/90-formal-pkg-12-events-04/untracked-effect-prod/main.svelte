<script>
	import { log, fail, error, fire } from './lib.js';

	function createEffect() {
		$effect(() => {});
	}
	let s0 = $state(1);
	let s1 = $state(1);
	let s2 = $state(1);
	let s3 = $state(1);
	let s4 = $state(undefined);
	let s5 = $state(0);
	s4 = () => log('state handler', s0);
	$effect(() => {
		log('before', s1);
		s5 ? (fire(0, 'click'), fire(0, 'ping')) : undefined;
		log('tracking in the effect', $effect.tracking());
		createEffect();
		log('after', s2);
	});

	export const steps = {
		"(s5 = 1)": () => (s5 = 1),
		"(s0 = 2)": () => (s0 = 2),
		"(s3 = 0)": () => (s3 = 0),
		"(s4 = () => log('replaced', undefined))": () => (s4 = () => log('replaced', undefined)),
		"(s1 = 2)": () => (s1 = 2),
		"(s2 = 2)": () => (s2 = 2)
	};
</script>

<div data-n="0" onclick={() => ((log('handler', s0), log('tracking', $effect.tracking()), createEffect()))} onping={s4} onpingcapture={s3 ? () => log('capture', s3) : fail(error('expression'))}></div>
