<svelte:options runes />

<script>
	import { say } from './run.js';
	let { p } = $props();
	say(9, 4);
</script>

t10;{p};
