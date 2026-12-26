<svelte:options runes={false} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { f: () => f, n: () => n, s: () => s };
	const g = build({fn: 'g', ret: {fn: 'undo g'}, reads: ['n']}, read);
	let f = build({fn: 'f'}, read);
	let n = build(1, read);
	let s = build('red', read);
	let shown = true;
	const ops = [
		() => { n = build(2, read); f = build({fn: 'h'}, read); },
		() => { n = build(4, read); s = build('blue', read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} data-n={n} class="b" class:c={n % 2} {@attach ev(g)} style:color={s}><b>{n}</b> text {#if n % 2}odd{/if}</p>{/if}
