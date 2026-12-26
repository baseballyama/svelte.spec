<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = {  };
	const f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	const g = build({fn: 'g', ret: {fn: 'undo g'}}, read);
	let shown = $state(true);
	const ops = [
		() => { },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach ev(f)} {@attach ev(g)}></p>{/if}
