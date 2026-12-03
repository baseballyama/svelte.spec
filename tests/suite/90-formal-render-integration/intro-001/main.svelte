<script>
	import { act, att, tr } from './directives.js';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<article onping={() => console.log('heard h1')} in:tr={{ label: 't2', ref: () => refs.e0 }} bind:this={refs.e0}>
		<section in:tr={{ label: 't4', ref: null }} use:act={'a5'} {@attach att('b6')}>
			<div in:tr={{ label: 't8', ref: () => refs.e7 }} bind:this={refs.e7} {@attach att('b9')} onping={() => console.log('heard h10')}>
				<span use:act={'a12'} in:tr={{ label: 't13', ref: () => refs.e11 }} onping={() => console.log('heard h14')} bind:this={refs.e11}></span>
			</div>
		</section>
	</article>
{/if}
