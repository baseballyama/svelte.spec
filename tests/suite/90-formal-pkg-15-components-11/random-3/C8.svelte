<svelte:options runes />

<script>
	import { get, refs } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10 } from './functions.svelte.js';
	import C9 from './C9.svelte';
	let { p } = $props();
	get(27, 'b');
	get(28, 'b');
	export function x() {
		return p + vars[1];
	}
</script>

<C9 p={p} bind:this={refs[33]} /><F10 p={vars[1]} />
