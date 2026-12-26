<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Child from './Child.svelte';
	let n = $state.raw(build(1));
	let c = $state.raw(build(0));
	let xs = $state.raw(build([1]));
	const fns = build({a1: {fn: 'a1'}, b1: {fn: 'b1'}, a2: {fn: 'a2'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, b3: {fn: 'b3'}});
	const ops = [
		() => { c = build(1); },
		() => { n = build(2); xs = build([2, 1, 3]); },
		() => { c = build(0); },
		() => { n = build(4); c = build(1); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div data-n={n} class="k" class:on={c} style:color={n % 2 ? 'red' : 'blue'} use:fns.a1 {@attach fns.b1}>text {n}{#if c}<b>yes</b>{:else}<i>no</i>{/if}{#each xs as x (x)}<u>{x}</u>{/each}<Child {n} /></div>{#if c}<p data-n={n} class="k" class:on={c} style:color={n % 2 ? 'red' : 'blue'} use:fns.a2 {@attach fns.b2}>text {n}{#if c}<b>yes</b>{:else}<i>no</i>{/if}{#each xs as x (x)}<u>{x}</u>{/each}<Child {n} /></p>{/if}{#each xs as x (x)}<section data-n={n} class="k" class:on={c} style:color={n % 2 ? 'red' : 'blue'} use:fns.a3 {@attach fns.b3}>{x} text {n}{#if c}<b>yes</b>{:else}<i>no</i>{/if}{#each xs as x (x)}<u>{x}</u>{/each}<Child {n} /></section>{/each}
