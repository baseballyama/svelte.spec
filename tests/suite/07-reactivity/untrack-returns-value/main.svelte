<svelte:options runes />

<script>
	import { untrack } from 'svelte';
	let calls = 0;
	let argc = -1;
	const result = untrack(function () {
		calls++;
		argc = arguments.length;
		return 42;
	});
	const none = untrack(() => {});
</script>

<p>{result} {typeof none} {calls} {argc}</p>
