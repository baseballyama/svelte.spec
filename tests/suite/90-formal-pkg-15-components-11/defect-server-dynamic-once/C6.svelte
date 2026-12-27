<svelte:options runes />

<script>
	import { pick } from './run.js';
	import C7 from './C7.svelte';
	let o14 = $state.raw(pick(14, () => [C7, null]));
</script>

<o14.C p={2} />
