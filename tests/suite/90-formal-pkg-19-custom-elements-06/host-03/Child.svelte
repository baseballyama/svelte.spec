<svelte:options customElement={{ tag: 'ce-f-p1906-host-03', shadow: 'none', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { getAllContexts, onMount } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	export let a = "f";
	let key0 = 0;
	console.log('keys -#0' + ' ' + [...getAllContexts().keys()].join());
	console.log('init -#1');
	onMount(() => { console.log('run -#2'); return () => console.log('teardown -#2'); });
	console.log('init -#3');
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [see($$props), see($$restProps)];
	}
</script>

x{show(a)}<C0 />{#if key0 === 0}<C1_0 />{:else if key0 === 1}<C1_1 />{/if}
