<script>
	import { act, att, tr } from './directives.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<section>
		<C0 />
		<span in:tr={{ label: 't11', ref: () => refs.e10 }} {@attach att('b12')} use:act={'a13'} bind:this={refs.e10}>
			<C1 />
		</span>
	</section>
	<article bind:this={refs.e16} in:tr={{ label: 't17', ref: () => refs.e16 }}>
		<article bind:this={refs.e18}>
			<div in:tr={{ label: 't20', ref: () => refs.e19 }} class={cls} onping={() => console.log('heard h21')} bind:this={refs.e19}>
				<article></article>
			</div>
			<article>
				<svelte:element this={'section'} bind:this={refs.e24} use:act={'a25'} class={cls} onping={() => console.log('heard h26')}></svelte:element>
				<svelte:element this={'section'}></svelte:element>
			</article>
		</article>
	</article>
{/if}
