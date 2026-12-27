<script>
	import { f, log, source } from './lib.svelte.js';
	import C2 from './C2.svelte';
	let { up, ev } = $props();
	$effect(() => log(f('f0', { boom: [0, '1', 'f0!'] }, () => source.a, () => source.c)));
	$effect.pre(() => log(f('f1', { boom: [0, '1', 'f1!'] }, () => source.a, () => source.a)));
</script>

<C2 ev={ev} />{#if f('f8', { is: '0' }, () => source.c)}{/if}
