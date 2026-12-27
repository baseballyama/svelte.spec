<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(3, 2);
</script>

t4;{p};
