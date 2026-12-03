<script>
	import { flushSync } from 'svelte';
	let go = $state(false);
	let items = $state([]);
	let done = false;
	let runs = 0;

	$effect(() => {
		runs++;
		if (go && !done) {
			done = true;
			items = [1, 2];
			flushSync();
		}
	});
</script>

<button onclick={() => (go = true)}>go</button>
<button onclick={() => (items = [3])}>replace</button>
<button onclick={() => console.log('runs ' + runs)}>runs</button>
{#each items as item}<p>{item}</p>{/each}
