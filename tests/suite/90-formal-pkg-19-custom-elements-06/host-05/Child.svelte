<svelte:options customElement={{ tag: 'ce-f-p1906-host-05', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { hasContext, onMount } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	export let a = "f";
	export let children;
	let key0 = 0;
	onMount(() => { console.log('run -#0'); });
	console.log('had -#1' + ' ' + hasContext('j'));
	onMount(() => { console.log('run -#2'); });
	console.log('had -#3' + ' ' + hasContext('j'));
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [see($$props), see($$restProps)];
	}
</script>

x<slot name="n">g</slot>{show(a)}{show(children)}<C0 />{#if key0 === 0}<C1_0 />{:else if key0 === 1}<C1_1 />{/if}
