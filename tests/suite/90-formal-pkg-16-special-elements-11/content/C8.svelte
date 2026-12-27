<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('d', {}, () => source.a));
	$effect.pre(() => log(f('nested-pre', {}, () => d0)));
	$effect(() => log(f('nested-effect', {}, () => source.b)));
	log(f('nested-run', {}, () => source.a));
</script>

<q>{#if true}{f('w', {}, () => d0, () => source.b)}{/if}</q>
