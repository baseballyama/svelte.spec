<svelte:options runes />

<script>
	import { mount, onMount, setContext, unmount } from 'svelte';
	import { called, caught, get, host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	let { p } = $props();
	setContext('a', 37);
	setContext('b', 73);
	get(49, 'a');
	onMount(() => {
		called('onMount', 53);
		get(50, 'b');
		caught(52, () => opened(52, mount(C19, { target: host(52), props: { p: 0 } })));
	});
	onMount(() => {
		called('onMount', 57);
		caught(55, () => unmount(C20));
		say(56, vars[1]);
	});
	onMount(() => {
		called('onMount', 59);
		get(58, 'b');
	});
	export function x() {
		return vars[0];
	}
</script>

t60;{p + vars[0]};
