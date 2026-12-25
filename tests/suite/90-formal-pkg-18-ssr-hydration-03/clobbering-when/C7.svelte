<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f167","value":"a"}, true);
	p.call(hydratable, "k", {"label":"f168","value":"b"}, true);
	await p.sleep(3);
	p.fail("the content fails first");
</script>

<p>C7</p>
