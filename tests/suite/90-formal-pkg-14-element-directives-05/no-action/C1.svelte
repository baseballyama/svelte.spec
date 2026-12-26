<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const r = build({tag: 'r', r0: {fn: 'r0', ret: undefined}, r1: {fn: 'r1', ret: null}, r2: {fn: 'r2', ret: 0}, r3: {fn: 'r3', ret: ''}, r4: {fn: 'r4', ret: false}, r5: {fn: 'r5', ret: 1}, r6: {fn: 'r6', ret: 'text'}, r7: {fn: 'r7', ret: {}}, r8: {fn: 'r8', ret: {tag: 'falsy', update: 0, destroy: null}}, r9: {fn: 'r9', ret: {fn: 'fn'}}});
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { x = build({}); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:r.r0={ev(x)} use:r.r1={ev(x)} use:r.r2={ev(x)} use:r.r3={ev(x)} use:r.r4={ev(x)} use:r.r5={ev(x)} use:r.r6={ev(x)} use:r.r7={ev(x)} use:r.r8={ev(x)} use:r.r9={ev(x)}></p>{/if}
