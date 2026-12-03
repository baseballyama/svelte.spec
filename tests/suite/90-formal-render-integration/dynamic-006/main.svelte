<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import { counter } from './counter.js';
	counter.next = 0;
	const comps = [A, B, C];
	let k = $state(null);
	let v = $state(1);
	let inst = $state(null);
	const Cur = $derived(k === null ? null : comps[k]);
</script>

<button onclick={() => (k = 0)}>A</button>
<button onclick={() => (k = 1)}>B</button>
<button onclick={() => (k = 2)}>C</button>
<button onclick={() => (k = null)}>none</button>
<button onclick={() => v++}>inc</button>
<output>{inst ? inst.id : 'null'}</output>
<Cur bind:this={inst} {v} />
