<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const o = build({tag: 'o', fn: 'o', m: {fn: 'm', ret: {tag: 'm', update: {fn: 'update'}, destroy: {fn: 'destroy'}}}, 'm-x': {fn: 'mx', ret: {tag: 'mx', update: {fn: 'update'}, destroy: {fn: 'destroy'}}}, '1': {fn: 'one'}, $_9: {fn: 'dollar'}, 'é': {tag: 'e', r: {fn: 'r'}}, p: {tag: 'p', q: {fn: 'q'}, 'q-r': {fn: 'qr'}}});
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:o.m={ev(x)} use:o.p.q use:o.m-x={ev(x)} use:o.1 use:o.é.r use:o.$_9 use:o?.m use:o.p?.q-r use:o.m. use:o..m></p>{/if}
