<script>
	import { build, ev, handled } from './lib.js';
	const read = { n: () => n, f: () => f };
	let n = build(1, read);
	let f = build({fn: 'f', ret: {fn: 'undo f'}, reads: ['n']}, read);
	let shown = true;
	const ops = [
		() => { n = build(2, read); },
		() => { f = build({fn: 'f', ret: {fn: 'undo f'}, reads: ['n']}, read); },
		() => { f = build(null, read); },
		() => { f = build({fn: 'g', ret: {fn: 'undo g'}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} {@attach ev(f)} data-n={n}></p>{/if}
