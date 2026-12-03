<script>
	import { toStore } from 'svelte/store';

	let { data } = $props();
	const current = toStore(() => data.value);
</script>

<p>{$current}</p>
