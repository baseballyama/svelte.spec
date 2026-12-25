<script>
	import { hydratable, hydrate, mount, unmount, flushSync } from 'svelte';
	import { render } from 'svelte/server';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	import Late from './Late.svelte';
	import { p } from './p.js';
	import C0 from './C0.svelte';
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
		p.call(hydratable, "k", {"label":"f3268","value":"main"}, true);
		p.start(render(C0));
	}
</script>

<p>x</p>
<Child run={child} />
<Late />
