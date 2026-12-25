<script>
	import { event, f0 } from './trace.js';
	import E2 from './E2.svelte';
	import E3 from './E3.svelte';
	import E4 from './E4.svelte';

	let v0 = $state.raw(true);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);
	const d0 = $derived(v2 + 1);
	const d1 = $derived(d0 + d0);
	const g = {
		get v0() {
			return v0;
		},
		get v1() {
			return v1;
		},
		get v2() {
			return v2;
		},
		get d0() {
			return d0;
		},
		get d1() {
			return d1;
		}
	};
</script>

<button onclick={() => { v2 = 2; }}>set</button>
<button onclick={() => { v0 = false; v2 = 5; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v2 = 7; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" out:v1={d1} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<E2 id="e2" {g} />
		<E3 id="e3" {g} />
		<E4 id="e4" {g} />
	{/if}
</output>
