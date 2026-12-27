<script>
	import { acts, log } from './state.js';
	let v = $state(false);
	acts.vars = () => ({ v });
</script>

<details data-el ontoggle={() => log.push(v)} bind:open={v}><summary>s</summary></details>
