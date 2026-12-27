<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(6, 3);
</script>

t7;{p};
