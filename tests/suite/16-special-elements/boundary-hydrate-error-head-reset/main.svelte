<script>
	import Throws from './Throws.svelte';
	import Head from './Head.svelte';

	const control = { fail: true };
</script>

<svelte:boundary>
	<Throws {control} />
	<Head />
	{#snippet failed(error, reset)}
		<button
			onclick={() => {
				control.fail = false;
				reset();
			}}>reset</button
		>
	{/snippet}
</svelte:boundary>
