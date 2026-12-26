<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a'});
	const c = build({fn: 'c'});
	const n = build(undefined);
	const z = build(null);
	const o = build({tag: 'o', z: null});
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

{#if shown}<p use:a use:n?.b={ev(x)} use:o.z?.b use:n?.b.c.d use:z?.b-c use:o?.none={ev(x)} use:c></p>{/if}
