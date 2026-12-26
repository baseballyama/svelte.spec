<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let xs = $state.raw(build([1]));
	let f = $state.raw(build({fn: 'f1'}));
	const fns = build({});
	const ops = [
		() => { xs = build([1, 2]); f = build({fn: 'f2'}); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i {@attach f}>{x}</i>{/each}
