<svelte:options runes />

<script>
	import { pick } from './run.js';
	import C5 from './C5.svelte';
	let o11 = $state.raw(pick(11, () => [null, C5]));
</script>

<o11.C p={0} />t12;
