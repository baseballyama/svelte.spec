<script>
	import { acts, log } from './state.js';
	let v = $state(false);
	acts.vars = () => ({ v });
</script>

<details data-el bind:open={v} ontoggle={() => log.push(v)}><summary>s</summary></details>
