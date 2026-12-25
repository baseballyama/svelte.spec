<svelte:options customElement={{ tag: 'ce-f-p1906-host-01', shadow: 'none', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { getContext } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	let { a, children, ...rest } = $props();
	let key0 = $state.raw(1);
	console.log('got -#0' + ' ' + (getContext('k') ?? 'none'));
	console.log('init -#1');
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

x<slot /><slot name="n">g</slot>{show(a)}{show(children)}<C0 />{#if key0 === 0}<C1_0 />{:else if key0 === 1}<C1_1 />{/if}
