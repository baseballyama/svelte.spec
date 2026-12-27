<script>
	import { acts } from './state.js';
	let v = $state(3);
	let type = $state('number');
	acts.vars = () => ({ v });
</script>

<input data-el bind:value={v} type={type} />
