<script>
	import { hydratable, hydrate, mount, unmount, flushSync } from 'svelte';
	import { render } from 'svelte/server';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	import Late from './Late.svelte';
	import { p } from './p.js';
	let { run, child } = $props();
	export const api = {
		hydratable, hydrate, mount, unmount, flushSync, Self,
		// an effect of the component whose script is running
		effect(f) {
			$effect(f);
		}
	};
	let on_client = false;
	$effect.root(() => {
		on_client = true;
	})();
	if (on_client) {
		run?.();
	} else {
		p.call(hydratable, "k", {"label":"f3181","value":"server k"}, true);
		p.call(hydratable, "p", {"label":"f3182","value":{"obj":[["q",{"promise":1,"value":"server p"}]]}}, true);
		p.call(hydratable, "n", {"label":"f3183","value":{"num":"1"}}, true);
	}
</script>

<p>x</p>
<Child run={child} />
<Late />
