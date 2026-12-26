<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { n: () => n, g: () => g };
	const f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	let n = $state.raw(build(1, read));
	let g = $state.raw(build({fn: 'g'}, read));
	let shown = $state(true);
	const ops = [
		() => { n = build(0, read); },
		() => { n = build('', read); },
		() => { n = build(2, read); },
		() => { n = build(null, read); g = build(undefined, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(n && f)} {@attach ev(g)}></p>{/if}
