<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f1182","value":{"num":"0"}}, true);
		p.call(hydratable, "m", {"label":"f1183","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"f1184","value":{"num":"1"}}, true);
		p.call(hydratable, "k", {"label":"f1185","value":{"obj":[["a",{"count":true}]]}}, true);
	};
	p.fns.g();
	void p.sleep(786).then(() => {
		p.call(hydratable, "m", {"label":"f1186","value":{"arr":[{"obj":[["a",{"num":"1"}]]},{"num":"1"}]}}, true);
	}).catch(() => {});
</script>

<p>C14</p>
