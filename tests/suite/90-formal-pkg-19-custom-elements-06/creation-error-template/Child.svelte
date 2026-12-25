<svelte:options customElement={{ tag: 'ce-f-p1906-creation-error-template', shadow: 'none' }} />

<script module>
	const plan = ["template"];
	let attempts = 0;
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { onDestroy, onMount, getAbortSignal } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	const fail = plan[attempts];
	if (fail) attempts++;
	if (fail === 'script') getAbortSignal();
	let { ...rest } = $props();
	let key0 = $state.raw(null);
	let n = $state(0);
	function finish() {
		if (fail === 'template') n++;
		return '';
	}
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

x<slot name="n">f</slot><C0 />{#if key0 === 0}<C1_0 />{:else if key0 === 1}<C1_1 />{/if}{finish()}
