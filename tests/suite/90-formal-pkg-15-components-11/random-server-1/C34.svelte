<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 17);
	setContext('w104', 52);
	onMount(() => {
		called('onMount', 106);
		get(105, 'w87');
	});
	say(107, p + vars[0]);
	export function x() {
		return 2;
	}
</script>

{p + vars[1]};
