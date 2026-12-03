<script>
	import { act, att, tr } from './directives.js';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<svelte:element this={'span'} class={cls} bind:this={refs.e0}>
		<article></article>
		<section>
			<span bind:this={refs.e3} in:tr={{ label: 't4', ref: () => refs.e3 }} class={cls}>
				<span in:tr={{ label: 't6', ref: () => refs.e5 }} bind:this={refs.e5}></span>
				<span in:tr={{ label: 't8', ref: null }}></span>
			</span>
			<span use:act={'a10'}>
				<div></div>
			</span>
		</section>
	</svelte:element>
{/if}
