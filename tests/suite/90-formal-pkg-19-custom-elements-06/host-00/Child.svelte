<svelte:options customElement={{ tag: 'ce-f-p1906-host-00', shadow: 'none', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { onMount } from 'svelte';
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';
	let { a, ...rest } = $props();
	let key0 = $state.raw(1);
	$effect(() => { console.log('run -#0'); });
	onMount(() => { console.log('run -#1'); });
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

x<slot /><slot name="n">g</slot>{show(a)}{#if key0 === 0}<C0_0 />{:else if key0 === 1}<C0_1 />{/if}
