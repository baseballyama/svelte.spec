<script>
	import { fork } from 'svelte';
	import Child from './Child.svelte';

	let show = $state(false);
	let other = $state(false);
	let f = null;
	let g = null;
</script>

<button onclick={() => (f = fork(() => (show = true)))}>fork</button>
<button onclick={() => f?.commit()}>commit</button>
<button onclick={() => (g = fork(() => (other = true)))}>fork other</button>
<button onclick={() => g?.commit()}>commit other</button>

<div id="a">
	<svelte:boundary>
		{#if show}
			<Child />
		{/if}

		{#snippet failed()}
			<p>failed</p>
		{/snippet}
	</svelte:boundary>
</div>

<div id="b">
	<svelte:boundary>
		{#if other}
			{await Promise.reject(new Error('boom'))}
		{/if}

		{#snippet failed()}
			<p>failed</p>
		{/snippet}
	</svelte:boundary>
</div>
