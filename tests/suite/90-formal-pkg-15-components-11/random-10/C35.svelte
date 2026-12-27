<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 61);
	setContext('w111', 51);
	onDestroy(() => {
		called('onDestroy', 114);
		get(112, 'w111');
		get(113, 'w102');
	});
	$effect(() => {
		called('$effect', 116);
		say(115, p);
	});
	export function x() {
		return vars[1];
	}
</script>

{vars[0]};{vars[0]};{p + vars[0]};
