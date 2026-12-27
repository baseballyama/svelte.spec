<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('w1', 30);
	say(6, vars[1]);
	onDestroy(() => {
		called('onDestroy', 9);
		get(7, 'w1');
		get(8, 'w1');
	});
	get(10, 'w1');
	get(11, 'w1');
	export function x() {
		return 7;
	}
</script>

{vars[1]};
