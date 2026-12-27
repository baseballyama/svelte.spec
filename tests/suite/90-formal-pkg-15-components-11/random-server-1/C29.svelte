<svelte:options runes />

<script>
	import { mount, onDestroy } from 'svelte';
	import { called, get, host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C30 from './C30.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 91);
		get(89, 'a');
		say(90, 4);
	});
	opened(93, mount(C30, { target: host(93), props: { p: 0 } }));
	export function x() {
		return p;
	}
</script>

{vars[1]};{2};t94;
