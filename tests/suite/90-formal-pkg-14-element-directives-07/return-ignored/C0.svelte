<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { x: () => x };
	const r = build({r0: {fn: 'r0', reads: ['x'], ret: undefined}, r1: {fn: 'r1', reads: ['x'], ret: null}, r2: {fn: 'r2', reads: ['x'], ret: 0}, r3: {fn: 'r3', reads: ['x'], ret: 1}, r4: {fn: 'r4', reads: ['x'], ret: 'text'}, r5: {fn: 'r5', reads: ['x'], ret: true}, r6: {fn: 'r6', reads: ['x'], ret: {tag: 'object'}}, r7: {fn: 'r7', reads: ['x'], ret: {tag: 'destroy', destroy: {fn: 'destroy'}}}, r8: {fn: 'r8', reads: ['x'], ret: [{fn: 'item'}]}}, read);
	let x = $state.raw(build(1, read));
	let shown = $state(true);
	const ops = [
		() => { x = build(2, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p data-x={x} {@attach ev(r.r0)} {@attach ev(r.r1)} {@attach ev(r.r2)} {@attach ev(r.r3)} {@attach ev(r.r4)} {@attach ev(r.r5)} {@attach ev(r.r6)} {@attach ev(r.r7)} {@attach ev(r.r8)}></p>{/if}
