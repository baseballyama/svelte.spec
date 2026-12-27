<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { ask } from './record.js';
	import Child_2 from './Child_2.svelte';
	import Last_2 from './Last_2.svelte';
	let { given } = $props();
	let s0 = $state(1);
	let s1 = $state(0);
	given((writes) => {
		for (const [i, value] of writes) {
			if (i === 0) s0 = value;
			if (i === 1) s1 = value;
		}
	});
</script>
<p>{s0}</p>{#if s1}<b>{await ask(0, (s0 + 1))}</b><Child_2 s0={s0} s1={s1} /><Last_2 v0={s0} />{/if}<q>{s1}</q>
