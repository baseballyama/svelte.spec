<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f17 as F17 } from './functions.svelte.js';
	get(47, 'b');
	caught(61, () => rendered(61, render(F17, { props: { p: vars[1] } })));
	onMount(() => {
		called('onMount', 63);
		get(62, 'b');
	});
</script>

t64;
