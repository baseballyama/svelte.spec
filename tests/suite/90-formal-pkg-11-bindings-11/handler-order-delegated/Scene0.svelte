<script>
	import { acts, log } from './state.js';
	let v = $state("a");
	acts.vars = () => ({ v });
</script>

<input data-el oninput={() => log.push(v)} bind:value={v} />
