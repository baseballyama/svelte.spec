<script>
	import { fork } from 'svelte';

	const updated = $state({ x: 1 });
	const deleted = $state({ x: 1 });
	const list = $state([1, 2]);

	function run() {
		fork(() => {
			updated.x = 2;
			delete deleted.x;
			list.length = 0;
		}).discard();
		console.log(JSON.stringify([updated, deleted, list]));
	}
</script>

<button onclick={run}>run</button>
