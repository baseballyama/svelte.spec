<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({fn: 'b', ret: {tag: 'b', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const c = build({fn: 'c', ret: {tag: 'c', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const o = build({tag: 'o'});
	let x = $state.raw(build(1));
	let y = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(4); },
		() => { x = build(7); },
		() => { x = build(8); },
		() => { x = build(10); },
		() => { y = build('1'); },
		() => { y = build(2); },
		() => { y = build(null); },
		() => { y = build(undefined); },
		() => { y = build(0); },
		() => { x = build(11); y = build(0); },
		() => { x = build(14); y = build(false); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a={ev(x % 3)} use:b={ev([x, o][1])} use:c={ev(y)} use:a={ev(y === 0 ? 0 : 'one')}></p>{/if}
