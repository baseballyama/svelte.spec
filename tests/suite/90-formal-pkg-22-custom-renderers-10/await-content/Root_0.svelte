<svelte:options runes={true} />
<script>
	import { ask } from './record.js';
	import Child_0 from './Child_0.svelte';
	let { given } = $props();
	let s0 = $state(1);
	let s1 = $state(5);
	let d0 = $derived((s0 + s0));
	given((writes) => {
		for (const [i, value] of writes) {
			if (i === 0) s0 = value;
			if (i === 1) s1 = value;
		}
	});
</script>
<p>{s0} {d0}</p><Child_0 v3={await ask(0, (s0 + 1))} v1={s1} />{#if s1}<i>{s0}</i>{/if}<u>{await ask(1, s0)}</u>
