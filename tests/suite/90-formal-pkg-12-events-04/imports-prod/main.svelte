<script>
	import { log, fire, c0, setC0, c1, setC1 } from './lib.js';

	setC0(() => log('first', undefined));
	setC1(() => log('other', undefined));

	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"setC0(() => log('second', undefined))": () => setC0(() => log('second', undefined)),
		"setC1(undefined)": () => setC1(undefined),
		"setC0(null)": () => setC0(null),
		"setC0(() => log('third', undefined))": () => setC0(() => log('third', undefined))
	};
</script>

<div data-n="0" onclick={c0} onping={c0} onpingcapture={c1}></div>
