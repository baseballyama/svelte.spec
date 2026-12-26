<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, m: () => m, f: () => f, o: () => o };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let n = $state.raw(build(1, read));
	let m = $state.raw(build(1, read));
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let o = $state.raw(build({'data-o': 1}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { n = build(2, read); },
		() => { o = build({'data-o': 2, 'data-q': 3}, read); },
		() => { n = build(3, read); o = build({}, read); },
		() => { m = build(2, read); },
		() => { n = build(4, read); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 data-n={n} {@attach (node) => inline('i', node)} {@attach a} {@attach f} label={n} {@attach m && ((node) => inline('j', node))} {@attach (node) => inline('k', node, m)} {...o} />
{/if}
