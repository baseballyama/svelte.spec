<script>
	import Child from './Child.svelte';
	import Other from './Other.svelte';

	let show = $state(false);
	let Dynamic = $state(Child);
	let tag = $state('div');

	function t(node, params, { direction }) {
		console.log(`${node.textContent} ${direction}`);
		return {};
	}
</script>

{#snippet s()}
	<em transition:t>snippet</em>
{/snippet}

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => (Dynamic = Dynamic === Child ? Other : Child)}>dynamic</button>
<button onclick={() => (tag = tag ? null : 'div')}>tag</button>

{#if show}
	<p transition:t>direct</p>
	<Child {t} name="child" />
	{@render s()}
	<Dynamic {t} name="dynamic" />
	<svelte:element this={tag} transition:t>element</svelte:element>
	{#if show}<p transition:t>nested</p>{/if}
	<svelte:boundary><p transition:t>boundary</p></svelte:boundary>
{/if}
