<script>
	import { fade } from 'svelte/transition';

	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => (items = items.filter((i) => i !== 'b'))}>remove b</button>
<button onclick={() => (items = [])}>clear</button>
<output>{#each items as item (item)}<p out:fade={{ duration: 100 }}>{item}</p>{:else}<i out:fade={{ duration: 100 }}>empty</i>{/each}</output>
