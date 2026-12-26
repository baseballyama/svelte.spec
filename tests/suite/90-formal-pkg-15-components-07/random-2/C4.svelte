<svelte:options runes={true} />

<script>
	import * as svelte from 'svelte';
	import { run, say } from './run.js';

	let { children } = $props();
	run(13, () => svelte.beforeUpdate(() => {
		say(12);
	}));
</script>

{@render children?.()}
