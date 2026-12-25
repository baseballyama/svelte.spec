<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);

	const pending = new Map();

	function load(key, value, signal) {
		return new Promise((resolve) => pending.set(key + value, () => resolve(key + value)));
	}

	export function set(value) {
		count = value;
	}
	export function settle(key) {
		pending.get(key)();
	}
</script>

<p>{count} {await load('a', count, getAbortSignal())}</p>

<svelte:boundary>
	<div>{await load('b', count)}</div>

	{#snippet pending()}
		<i>pending</i>
	{/snippet}
</svelte:boundary>
