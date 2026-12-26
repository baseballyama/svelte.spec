<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { n: () => n, f: () => f };
	const g = build({fn: 'g', ret: {fn: 'undo g'}}, read);
	let n = $state.raw(build(1, read));
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let shown = $state(true);
	const ops = [
		() => { n = build(0, read); },
		() => { n = build(1, read); },
		() => { f = build({fn: 'h', ret: {fn: 'undo h'}}, read); },
		() => { f = build({fn: 'i'}, read); n = build(0, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} {@attach ev(f)} {@attach ev(n ? f : g)} {@attach ev(g)}></p>{/if}
