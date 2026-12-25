<script>
	import { untrack } from 'svelte';

	let { s } = $props();

	$effect(() => {
		s.v4 = untrack(() => s.v0);
	});

	$effect(() => {
		s.v5 = untrack(() => s.v1);
	});

	$effect(() => {
		s.v6 = untrack(() => s.v2);
	});

	$effect(() => {
		s.v7 = untrack(() => s.v3);
	});
</script>
