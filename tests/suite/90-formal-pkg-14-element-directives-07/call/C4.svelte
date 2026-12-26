<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = {  };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const n = build(undefined, read);
	let shown = $state(true);
	const ops = [
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(a)} {@attach ev(n.p)} {@attach ev(a)}></p>{/if}
