<script>
	import { acts, log } from './state.js';
	const gates = [];
	const gate = (v) => new Promise((f) => gates.push(() => f(v)));
	acts.settle = () => gates.shift()();
	const refs = $state(await gate({ el: null }));
	log.push('step');
</script>

<p data-el bind:this={() => refs.el, (x) => {
	refs.el = x;
	log.push('set');
}}></p>
