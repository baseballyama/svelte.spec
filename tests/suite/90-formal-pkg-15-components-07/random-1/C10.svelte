<svelte:options runes={true} />

<script>
	import * as svelte from 'svelte';
	import { run, say } from './run.js';

	let { children } = $props();
	run(36, () => svelte.afterUpdate(() => {
		say(35);
	}));
</script>

{@render children?.()}
{@render children?.()}
