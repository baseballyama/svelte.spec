<svelte:options runes={false} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { n: () => n, o: () => o, h: () => h };
	const f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	const g = build({fn: 'g', ret: {fn: 'undo g'}}, read);
	let n = build(1, read);
	let o = build({tag: 'o', m: {fn: 'm', ret: {fn: 'undo m'}}}, read);
	let h = build({fn: 'h', ret: {fn: 'undo h'}}, read);
	let shown = true;
	const ops = [
		() => { n = build(3, read); },
		() => { n = build(2, read); },
		() => { n = build(4, read); },
		() => { o = build({tag: 'p', m: {fn: 'm', ret: {fn: 'undo m'}}}, read); },
		() => { o = build({tag: 'p', m: {fn: 'm', ret: {fn: 'undo m'}}}, read); h = build({fn: 'h', ret: {fn: 'undo h'}}, read); },
		() => { n = build(6, read); o = build({tag: 'q', m: {fn: 'q'}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(n % 2 ? f : g)} {@attach ev(o.m)} {@attach ev(h)}></p>{/if}
