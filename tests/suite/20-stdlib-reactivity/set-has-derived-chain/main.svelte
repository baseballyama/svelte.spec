<script lang="ts">
	import { SvelteSet } from 'svelte/reactivity';

	const ids = [0, 1, 2];
	const seen = new SvelteSet<number | undefined>();

	const unseen = $derived(ids.filter((id) => !seen.has(id)));
	const current = $derived(unseen.at(0));
</script>

<button onclick={() => seen.add(current)}>see</button>
<output>{current} [{unseen.join(',')}]</output>
