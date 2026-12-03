<script lang="ts">
	import { onDestroy } from 'svelte';

	const { callback }: { callback: () => void } = $props();

	onDestroy(() => {
		callback();
	});
</script>

<p>teardown</p>
