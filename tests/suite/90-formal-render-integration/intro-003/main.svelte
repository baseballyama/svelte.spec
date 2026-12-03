<script>
	import { act, att, tr } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<svelte:element this={'article'} {@attach att('b1')} class={cls}>
		<C0 />
		<article use:act={'a12'}>
			<svelte:element this={'article'} onping={() => console.log('heard h14')}></svelte:element>
		</article>
	</svelte:element>
	<span>
		<section in:tr={{ label: 't17', ref: () => refs.e16 }} bind:this={refs.e16}></section>
	</span>
{/if}
