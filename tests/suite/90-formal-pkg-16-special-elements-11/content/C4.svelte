<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('d', {}, () => source.a));
	$effect.pre(() => log(f('bare-pre', {}, () => d0)));
	$effect(() => log(f('bare-effect', {}, () => source.b)));
	log(f('bare-run', {}, () => source.a));
</script>

<q>{#if true}{f('w', {}, () => d0, () => source.b)}{/if}</q>
