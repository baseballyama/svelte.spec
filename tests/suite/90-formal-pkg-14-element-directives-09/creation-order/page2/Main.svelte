<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let xs = $state.raw(build([1, 2]));
	let c = $state.raw(build(1));
	const fns = build({a: {fn: 'a'}, b: {fn: 'b'}});
	const ops = [
		() => { xs = build([1]); c = build(0); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<div use:fns.a>{#if c}<i use:fns.b>{x}</i>{/if}</div>{/each}
