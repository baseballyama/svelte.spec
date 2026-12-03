<script>
	import { act, att, tr } from './directives.js';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<span>
		<svelte:element this={'span'}>
			<span>
				<svelte:element this={'span'} onping={() => console.log('heard h4')}></svelte:element>
				<article in:tr={{ label: 't6', ref: () => refs.e5 }} use:act={'a7'} bind:this={refs.e5}></article>
			</span>
		</svelte:element>
	</span>
{/if}
