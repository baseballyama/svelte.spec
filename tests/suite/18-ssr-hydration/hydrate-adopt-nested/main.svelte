<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Layout from './Layout.svelte';
	import Nested from './Nested.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

{#snippet thing()}
	<em>thing</em>
{/snippet}

<Layout>
	<main>There should be one</main>
</Layout>
<div class="outer">
	<p class="inner">nested</p>
</div>
<p class="sib">
	<span>1</span>
	{#if true}
		<code>2</code>
	{/if}
</p>
<p class="expr">{1} 2 <span>3</span></p>
<div class="host">
	<Nested />
</div>
{#if true}
	{@render thing()}
{/if}
{#each [1, 2, 3] as n}
	{@render thing()}
{/each}
