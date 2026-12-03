<script>
	import { act, att, tr } from './directives.js';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<article bind:this={refs.e0}>
		<div>
			<section use:act={'a3'} bind:this={refs.e2} onping={() => console.log('heard h4')}>
				<span></span>
				<svelte:element this={'div'}></svelte:element>
			</section>
		</div>
	</article>
	<span bind:this={refs.e7}>
		<svelte:element this={'div'} onping={() => console.log('heard h9')}></svelte:element>
	</span>
{/if}
