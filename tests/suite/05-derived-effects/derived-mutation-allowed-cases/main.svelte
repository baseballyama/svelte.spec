<script>
	import { untrack } from 'svelte';
	let n = $state(1);
	let log = $state(0);
	let d = $derived.by(() => {
		let local = $state(0);
		local = n * 2;
		untrack(() => {
			log = n;
		});
		return local;
	});
</script>

<button onclick={() => n++}>inc</button>
<output>{d}</output>
