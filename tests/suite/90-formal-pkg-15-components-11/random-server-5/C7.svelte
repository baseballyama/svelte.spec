<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 7);
	onMount(() => {
		called('onMount', 17);
		say(16, p);
	});
	say(18, p);
	export function x() {
		return p + vars[0];
	}
</script>

t19;t20;{p + vars[0]};
