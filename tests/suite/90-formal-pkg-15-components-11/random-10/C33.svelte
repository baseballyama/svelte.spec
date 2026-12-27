<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	onDestroy(() => {
		called('onDestroy', 105);
		get(104, 'b');
	});
	get(106, 'a');
	get(107, 'b');
</script>

t108;{vars[1]};
