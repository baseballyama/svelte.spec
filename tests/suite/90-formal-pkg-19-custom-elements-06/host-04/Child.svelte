<svelte:options customElement={{ tag: 'ce-f-p1906-host-04', shadow: 'none', props: { cfg: {}, children: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { getAllContexts } from 'svelte';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';
	let props = $props();
	let key0 = $state.raw(1);
	$effect.pre(() => console.log('init -#0'));
	console.log('keys -#1' + ' ' + [...getAllContexts().keys()].join());
	$effect.pre(() => console.log('init -#2'));
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(props)];
	}
</script>

x<slot /><slot name="n" /><C0 /><C1 />{#if key0 === 0}<C2_0 />{:else if key0 === 1}<C2_1 />{/if}
