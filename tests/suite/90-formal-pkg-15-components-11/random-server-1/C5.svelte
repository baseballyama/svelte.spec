<svelte:options runes />

<script>
	import { onMount, unmount } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, refs, rendered, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f7 as F7 } from './functions.svelte.js';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	let { p } = $props();
	get(4, 'a');
	$effect(() => {
		called('$effect', 7);
		caught(6, () => unmount(C6));
	});
	caught(14, () => rendered(14, render(F7, { props: { p: p } })));
	onMount(() => {
		called('onMount', 16);
		say(15, p + vars[0]);
	});
	export function x() {
		return p + vars[0];
	}
</script>

<C9 p={6} bind:this={refs[23]} /><div><C10 p={vars[0]} /></div>
