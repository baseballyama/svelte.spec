<svelte:options runes={true} />
<script>
	import { ask } from './record.js';
	import Child_0 from './Child_0.svelte';
	import Last_0 from './Last_0.svelte';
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
<p>{s0}</p>{#if s1}<b>{await ask(0, (s0 + 1))}</b><Child_0 s0={s0} s1={s1} /><Last_0 v0={s0} />{/if}<q>{s1}</q>
