<script>
	import One from './One.svelte';
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#each state.l as i (i)}<p>{i}</p>{#each state.k as j (j)}<One {i} {j} />{/each}{#if state.b}<Two {i} />{/if}{/each}
