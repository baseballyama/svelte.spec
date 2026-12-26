<script>
	import { onDestroy } from 'svelte';
	import Outer from './Outer.svelte';
	import Sibling from './Sibling.svelte';
	import { makeLog } from './log.js';

	const s = $state({});
	const r = { main: undefined, mainInner: undefined, outerTop: undefined, outer: undefined, inner: undefined };
	const c = $state({"sel":[0,0,0,0,0,0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };

	log('script', 'page', () => r.main);
	$effect.pre(() => log('pre', 'page', () => r.main));
	onDestroy(() => log('tear', 'page destroyed', () => r.main));
	$effect(() => {
		log('effect', 'page', () => r.main);
		return () => log('tear', 'page', () => r.main);
	});
</script>

{#if c.sel[0] !== null}
	<p class="b" bind:this={() => r.main, (v) => { call('main', v); r.main = v; }}></p>
	{#if c.sel[1] !== null}
		<Outer {ctx}></Outer>
	{/if}
	<Sibling {ctx}></Sibling>
	{#if c.sel[2] !== null}
		<p class="b" bind:this={() => r.mainInner, (v) => { call('main inner', v); r.mainInner = v; }}></p>
	{/if}
{/if}
