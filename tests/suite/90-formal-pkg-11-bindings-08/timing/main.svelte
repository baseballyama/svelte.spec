<script>
	import { onDestroy } from 'svelte';
	import Child from './Child.svelte';
	import Late from './Late.svelte';
	import { makeLog } from './log.js';

	const s = $state({ el: 5, inst: undefined, child: null, late: 7 });
	const r = {};
	const c = $state({"sel":[null,0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };

	log('script', 'main', () => s.el);
	$effect.pre(() => log('pre', 'main', () => s.el));
	onDestroy(() => log('tear', 'main destroyed', () => s.el));
	$effect(() => {
		log('effect', 'main', () => s.el);
		return () => log('tear', 'main', () => s.el);
	});
</script>

<p class="b" bind:this={s.el}></p>
<Child {ctx} bind:this={s.inst}></Child>
{#if c.sel[0] !== null}
	<Late {ctx}></Late>
{/if}
