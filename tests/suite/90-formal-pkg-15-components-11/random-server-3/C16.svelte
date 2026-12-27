<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 69);
	say(37, 6);
	export function x() {
		return p + vars[0];
	}
</script>

t38;
