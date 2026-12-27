<svelte:options runes />
<script>
	import { build, canon, capture, captured, take, key } from './lib.js';
	import Child from './Child.svelte';
	capture();
	let f = $state.raw(build({fn: 'f1'}));
	let g = $state.raw(build({fn: 'g1'}));
	const fns = build({w: {fn: 'w'}, x: {fn: 'x'}, y: {fn: 'y'}, a: {fn: 'a'}, c: {fn: 'c'}, p: {fn: 'p'}, q: {fn: 'q'}, r: {fn: 'r'}, s: {fn: 's'}, d: {fn: 'd'}});
	const ops = [
		() => { f = build({fn: 'f2'}); },
		() => { g = build({fn: 'g2'}); },
		() => { f = build(null); },
		() => { g = build(null); },
		() => { f = build({fn: 'f1'}); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:window use:fns.w {@attach fns.x} /><svelte:body {@attach fns.y} /><div {...{ [key(0)]: fns.a }}><b {...{ [key(0)]: f }}></b></div><Child {@attach fns.c} {@attach g} {fns} {g} /><i></i><Child {@attach fns.c} {fns} g={null} /><em use:fns.p {...{ [key(1)]: fns.q, [key(0)]: fns.r }} {@attach fns.s}>text</em>
