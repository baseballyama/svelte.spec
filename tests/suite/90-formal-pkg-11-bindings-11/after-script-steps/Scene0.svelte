<script>
	import { acts, log } from './state.js';
	const gates = [];
	const gate = (v) => new Promise((f) => gates.push(() => f(v)));
	acts.settle = () => gates.shift()();
	let v = $state('before');
	acts.vars = () => ({ v });
	const given = await gate('given');
	log.push('step');
	v = given;
</script>

<input data-el bind:value={() => {
	log.push('get');
	return v;
}, (x) => (v = x)} />
