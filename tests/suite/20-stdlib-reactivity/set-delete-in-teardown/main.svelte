<script lang="ts">
	import { SvelteSet } from 'svelte/reactivity';
	import Teardown from './teardown.svelte';

	class Test {
		original = $state.raw([1, 2, 3]);
		ids = $derived(new SvelteSet(this.original));
	}

	let show = $state(true);
	const test = new Test();
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<Teardown callback={() => test.ids.delete(2)} />
{/if}
<output>{#each test.ids as id}<span>{id}</span>{/each}</output>
