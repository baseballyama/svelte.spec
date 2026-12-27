<script>
	import { acts, log } from './state.js';
	const gates = [];
	const gate = (v) => new Promise((f) => gates.push(() => f(v)));
	acts.settle = () => gates.shift()();
	const o = $state(await gate({ open: true }));
	log.push('step');
	acts.vars = () => ({});
	acts.close = () => (o.open = false);
</script>

<details data-el bind:open={o.open}><summary>s</summary></details>
