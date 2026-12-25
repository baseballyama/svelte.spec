<script>
	import { listen, look, t11_0, t4_0, t6_0, t9_0, write } from './trace.svelte.js';

	export { write, listen };
</script>

<svelte:boundary>
	<div id="e1"></div>
	{#if look(0).length}
		<div id="e2"></div>
		<svelte:boundary>
			<div id="e3"></div>
			<svelte:boundary>
				<div id="e4" in:t4_0.fn={t4_0.params}></div>
			</svelte:boundary>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e5"></div>
	{#if look(0).length}
		<div id="e6" in:t6_0.fn={t6_0.params}></div>
		<svelte:boundary>
			<div id="e7"></div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e8"></div>
	<svelte:boundary>
		{#if look(2).length}
			<svelte:boundary>
				<div id="e9" out:t9_0.fn={t9_0.params}></div>
			{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
		{/if}
	</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e10"></div>
	{#if look(4).length}
		<svelte:boundary>
			{#if look(5).length}
				<div id="e11" out:t11_0.fn|global={t11_0.params}></div>
			{/if}
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<div id="e12"></div>
