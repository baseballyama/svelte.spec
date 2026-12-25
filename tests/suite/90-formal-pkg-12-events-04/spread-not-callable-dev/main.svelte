<script>
	import { log, fire, thing } from './lib.js';

	let s0 = $state('text');
	let s1 = $state(5);

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"fire(3, 'click')": () => fire(3, 'click'),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = () => log('child', undefined))": () => (s0 = () => log('child', undefined)),
		"(s1 = () => log('child ping', undefined))": () => (s1 = () => log('child ping', undefined))
	};
</script>

<div data-n="0" onclick={() => log('parent', undefined)} onping={() => log('parent ping', undefined)}>
	<div data-n="1" {...{}} onclick={s0} onping={s1} onpingcapture={s0}></div>
	<svelte:element this="div" data-n="2" onclick={s0} onping={s1} onpingcapture={s0}></svelte:element>
</div>
<div data-n="3" {...{ onclick: true, onping: thing, onpingcapture: null }}></div>
