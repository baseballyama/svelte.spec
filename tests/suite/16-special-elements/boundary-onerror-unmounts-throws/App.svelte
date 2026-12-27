<script>
	let { onerror } = $props();
	let a = $state(0);

	function f() {
		if (a) throw new Error('content');
		return 'content';
	}

	export function fail() {
		a = 1;
	}
</script>

<svelte:boundary {onerror}>
	{f()}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
