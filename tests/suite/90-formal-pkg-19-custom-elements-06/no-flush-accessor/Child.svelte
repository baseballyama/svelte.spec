<svelte:options customElement={{ tag: 'ce-f-p1906-no-flush-accessor' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { onDestroy, onMount } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	let { a = "f", ...rest } = $props();
	let key0 = $state.raw(null);
	console.log('init -#0');
	$effect(() => { console.log('run -#1'); return () => console.log('teardown -#1'); });
	onMount(() => { console.log('run -#2'); return () => console.log('teardown -#2'); });
	onDestroy(() => console.log('teardown -#3'));
	$effect.pre(() => console.log('init -#4'));
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

{show(a)}<C0 />{#if key0 === 0}<C1_0 />{:else if key0 === 1}<C1_1 />{/if}
