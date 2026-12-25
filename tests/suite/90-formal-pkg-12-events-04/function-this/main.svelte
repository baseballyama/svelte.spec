<script>
	import { log, fire } from './lib.js';

	let s0 = $state(0);

	export const steps = {
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"fire(2, 'click')": () => fire(2, 'click'),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = 1)": () => (s0 = 1)
	};
</script>

<div data-n="0" onclick={function () { return log('function', this); }} onping={function () { return log('ping function', this); }} onpingcapture={() => log('capture arrow', this)}>
	<div data-n="1" onclick={() => log('arrow', this)} onping={() => log('ping arrow', this)}></div>
</div>
<div data-n="2" onclick={s0 ? function () { return log('second function', this); } : function () { return log('first function', this); }} onping={s0 ? function () { return log('second ping function', this); } : function () { return log('first ping function', this); }}></div>
