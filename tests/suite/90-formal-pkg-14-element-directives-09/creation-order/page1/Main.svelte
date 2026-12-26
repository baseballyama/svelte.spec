<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let xs = $state.raw(build([1]));
	let c = $state.raw(build(0));
	const fns = build({a: {fn: 'a'}});
	const ops = [
		() => { xs = build([1, 2]); c = build(1); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<div>{#if c}<i use:fns.a>{x}</i>{/if}</div>{/each}
