<script>
	import { acts, log } from './state.js';
	let v = $state("a");
	acts.vars = () => ({ v });
</script>

<input data-el bind:value={v} oninput={() => log.push(v)} />
