<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { f: () => f, x: () => x };
	const g = build({fn: 'g', ret: {fn: 'undo g'}, reads: ['x']}, read);
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let x = $state.raw(build(1, read));
	let shown = $state(true);
	const ops = [
		() => { f = build({fn: 'h', ret: {fn: 'undo h'}}, read); },
		() => { x = build(2, read); },
		() => { f = build({fn: 'i'}, read); x = build(3, read); },
		() => { f = build({fn: 'f', ret: {fn: 'undo f'}}, read); },
		() => { shown = false; },
		() => { },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} {@attach ev(g)} data-x={x}></p>{/if}
