<script>
	import { acts } from './state.js';
	const o = { a: 'x', b: 'y' };
	let k = $state('a');
	acts.other = () => (k = 'b');
</script>

<input data-el bind:value={o[k]} />
