<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a'});
	const b = build({fn: 'b'});
	const c = build({fn: 'c'});
	let x = $state.raw(build(1));
	let u = $state.raw(build(undefined));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a use:b={ev(x)} use:c={ev(u)}></p>{/if}
