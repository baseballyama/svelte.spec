<script>
	import { log, fire } from './lib.js';


	export const steps = {
		"fire(0, 'click')": () => fire(0, 'click'),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"fire(1, 'click')": () => fire(1, 'click'),
		"fire(1, 'ping')": () => fire(1, 'ping')
	};
</script>

<div data-n="0" {...{}} onclick={() => log('arrow', this)} onping={function () { return log('function', this); }}></div>
<svelte:element this="div" data-n="1" onclick={function () { return log('function', this); }} onping={() => log('arrow', this)}></svelte:element>
