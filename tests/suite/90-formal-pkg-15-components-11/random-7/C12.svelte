<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('a', 84);
	setContext('b', 22);
	onDestroy(() => {
		called('onDestroy', 39);
		get(38, 'w30');
	});
	get(40, 'b');
	get(41, 'w30');
	get(42, 'a');
	export function x() {
		return 4;
	}
</script>

t43;t44;{vars[1]};
