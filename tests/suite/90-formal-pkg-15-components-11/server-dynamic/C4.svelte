<svelte:options runes />

<script>
	import { pick } from './run.js';
	let { p } = $props();
	let o10 = $state.raw(pick(10, () => [undefined, undefined, undefined, undefined]));
</script>

t9;<o10.C p={0} />{p};
