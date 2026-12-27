<script>
	import { acts, log } from './state.js';
	const gates = [];
	const gate = (v) => new Promise((f) => gates.push(() => f(v)));
	acts.settle = () => gates.shift()();
	const a = await gate('a');
	log.push('first');
	let v = $state(await gate('b'));
	log.push('second');
</script>

<input data-el bind:value={() => {
	log.push('get');
	return v;
}, (x) => (v = x)} title={a} />
