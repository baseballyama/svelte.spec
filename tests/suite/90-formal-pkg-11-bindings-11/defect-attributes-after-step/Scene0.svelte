<script>
	import { acts, log } from './state.js';
	const gates = [];
	const gate = (v) => new Promise((f) => gates.push(() => f(v)));
	acts.settle = () => gates.shift()();
	let v = $state('bound');
	acts.vars = () => ({ v });
	const s = await gate({ value: 'spread', title: 't' });
</script>

<input data-el {...s} bind:value={v} />
