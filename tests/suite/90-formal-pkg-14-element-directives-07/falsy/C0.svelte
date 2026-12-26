<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { f: () => f, n: () => n };
	const g = build({fn: 'g', ret: {fn: 'undo g'}}, read);
	let f = $state.raw(build(undefined, read));
	let n = $state.raw(build(0, read));
	let shown = $state(true);
	const ops = [
		() => { f = build(null, read); },
		() => { f = build(false, read); },
		() => { f = build(0, read); },
		() => { f = build('', read); },
		() => { f = build(undefined, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} {@attach ev(n && g)} {@attach ev(undefined)} {@attach ev(null)} {@attach ev(false)} {@attach ev(0)} {@attach ev('')}></p>{/if}
