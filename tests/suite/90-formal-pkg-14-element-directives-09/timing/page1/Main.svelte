<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Child from './Child.svelte';
	let n = $state.raw(build(1));
	let c = $state.raw(build(0));
	let xs = $state.raw(build([1]));
	let tag = $state.raw(build('div'));
	const fns = build({a1: {fn: 'a1'}, b1: {fn: 'b1'}});
	const ops = [
		() => { c = build(1); },
		() => { n = build(2); tag = build('p'); xs = build([2, 1]); },
		() => { tag = build(null); },
		() => { n = build(3); tag = build('div'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:element this={tag} data-n={n} class="k" class:on={c} style:color={n % 2 ? 'red' : 'blue'} use:fns.a1 {@attach fns.b1}>text {n}{#if c}<b>yes</b>{:else}<i>no</i>{/if}{#each xs as x (x)}<u>{x}</u>{/each}<Child {n} /></svelte:element>
