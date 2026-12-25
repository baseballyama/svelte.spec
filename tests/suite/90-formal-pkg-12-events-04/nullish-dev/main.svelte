<script>
	import { log, fire, c0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(null);

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = () => log('child', undefined))": () => (s0 = () => log('child', undefined)),
		"(s1 = () => log('child ping', undefined))": () => (s1 = () => log('child ping', undefined)),
		"(s0 = null)": () => (s0 = null),
		"(s1 = undefined)": () => (s1 = undefined)
	};
</script>

<div data-n="0" onclick={() => log('parent', undefined)} onping={() => log('parent ping', undefined)}>
	<div data-n="1" onclick={s0} onping={s1} onpingcapture={c0}></div>
</div>
<div data-n="2" onclick={null} onping={undefined} onpingcapture={s0 ? undefined : [...[null]][0]}></div>
