<svelte:options customElement={{ tag: 'ce-f-p1906-host-02', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { onMount } from 'svelte';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';
	let { a = "f", ...rest } = $props();
	let key0 = $state.raw(0);
	onMount(() => { console.log('run -#0'); });
	console.log('init -#1');
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

x<slot name="n">g</slot>{show(a)}<C0 /><C1 />{#if key0 === 0}<C2_0 />{:else if key0 === 1}<C2_1 />{/if}
