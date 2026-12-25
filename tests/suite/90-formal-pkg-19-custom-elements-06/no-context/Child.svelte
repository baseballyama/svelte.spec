<svelte:options customElement={{ tag: 'ce-f-p1906-no-context' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import C0 from './C0.svelte';
	import C1_0 from './C1_0.svelte';
	let { ...rest } = $props();
	let key0 = $state.raw(null);
	console.log('got -#0' + ' ' + (getContext('k') ?? 'none'));
	console.log('had -#1' + ' ' + hasContext('k'));
	console.log('keys -#2' + ' ' + [...getAllContexts().keys()].join());
	setContext('j', 2);
	console.log('got -#4' + ' ' + (getContext('j') ?? 'none'));
	export function set(name, value) {
		if (name === 'key0') key0 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

x<C0 />{#if key0 === 0}<C1_0 />{/if}
