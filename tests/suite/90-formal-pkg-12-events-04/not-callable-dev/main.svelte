<script>
	import { log, fire, thing, Thing, c0, setC0 } from './lib.js';

	let s0 = $state('text');
	let s1 = $state(5);
	setC0('');

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"fire(3, 'click')": () => fire(3, 'click'),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = true)": () => (s0 = true),
		"(s0 = () => log('child', undefined))": () => (s0 = () => log('child', undefined)),
		"(s1 = null)": () => (s1 = null)
	};
</script>

<div data-n="0" onclick={() => log('parent', undefined)} onping={() => log('parent ping', undefined)} onpingcapture={s1 ? s1 : () => log('capture', undefined)}>
	<div data-n="1" onclick={s0} onping={s1}></div>
</div>
<div data-n="2" onclick={thing} onping={false} onpingcapture={c0}></div>
<div data-n="3" onclick={[...[s0]][0]} onping={new Thing()} onpingcapture={0}></div>
