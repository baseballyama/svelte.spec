<svelte:options runes={true} />
<script>
	import { ask } from './record.js';
	import Child_3 from './Child_3.svelte';
	import Other_3 from './Other_3.svelte';
	let { given } = $props();
	let s0 = $state(0);
	let s1 = $state(1);
	given((writes) => {
		for (const [i, value] of writes) {
			if (i === 0) s0 = value;
			if (i === 1) s1 = value;
		}
	});
</script>
{#if await ask(0, (s0 ? -1000 : 7))}<Child_3 v2={s0} />on{/if}<p>{await ask(1, s1)}</p><Other_3 v3={s1} />
