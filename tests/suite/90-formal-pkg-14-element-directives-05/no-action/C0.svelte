<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const u = build(undefined);
	const z = build(null);
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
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

{#if shown}<p use:u use:z use:u={ev(x)} use:z={ev(x)} use:a={ev(x)}></p>{/if}
