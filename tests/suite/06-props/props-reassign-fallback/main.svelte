<script>
	import Child from './Child.svelte';

	let n = $state(0);
	const p = {
		get c() {
			n;
			return undefined;
		}
	};
</script>

<Child {...p} />
<button onclick={() => n++}>rerun</button>
