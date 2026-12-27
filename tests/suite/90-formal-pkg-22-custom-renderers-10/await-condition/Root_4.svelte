<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { ask } from './record.js';
	import Child_4 from './Child_4.svelte';
	import Other_4 from './Other_4.svelte';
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
{#if await ask(0, (s0 ? -1000 : 7))}<Child_4 v2={s0} />on{/if}<p>{await ask(1, s1)}</p><Other_4 v3={s1} />
