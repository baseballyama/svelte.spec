<script>
	import { event, f0 } from './trace.js';
	import E1 from './E1.svelte';
	import E2 from './E2.svelte';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);

	const g = {
		get v0() {
			return v0;
		},
		get v1() {
			return v1;
		},
		get v2() {
			return v2;
		}
	};
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v2 = 2; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v2 = 3; }}>set</button>
<button onclick={() => { v2 = 4; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<E1 id="e1" {g} />
		<E2 id="e2" {g} />
	{/if}
</output>
