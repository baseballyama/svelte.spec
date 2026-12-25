<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(228877);
	void p.sleep(5433).then(() => {
		p.call(hydratable, "k", {"label":"f1806","value":{"arr":[{"promise":432911,"value":{"arr":[{"num":"1"}]}},{"promise":79345,"value":{"arr":[{"num":"0"}]}}]}}, true);
	}).catch(() => {});
</script>

<p>C4</p>
