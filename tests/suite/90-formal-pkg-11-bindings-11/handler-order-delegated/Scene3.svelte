<script>
	import { acts, log } from './state.js';
	let v = $state(false);
	acts.vars = () => ({ v });
</script>

<input data-el type="checkbox" bind:checked={v} onchange={() => log.push(v)} />
