<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { ask } from './record.js';
	import Child_1 from './Child_1.svelte';
	import Other_1 from './Other_1.svelte';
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
{#if await ask(0, (s0 ? -1000 : 7))}<Child_1 v2={s0} />on{/if}<p>{await ask(1, s1)}</p><Other_1 v3={s1} />
