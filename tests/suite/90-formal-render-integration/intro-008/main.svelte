<script>
	import { act, att, tr } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<section onping={() => console.log('heard h1')}>
		<div {@attach att('b3')} use:act={'a4'} use:act={'a5'} onping={() => console.log('heard h6')}>
			<div bind:this={refs.e7}>
				<article in:tr={{ label: 't9', ref: null }}></article>
			</div>
			<div>
				<article bind:this={refs.e11} in:tr={{ label: 't12', ref: () => refs.e11 }} {@attach att('b13')} onping={() => console.log('heard h14')}></article>
				<section bind:this={refs.e15} {@attach att('b16')} class={cls} onping={() => console.log('heard h17')}></section>
			</div>
		</div>
	</section>
	<div use:act={'a19'} in:tr={{ label: 't20', ref: () => refs.e18 }} bind:this={refs.e18}>
		<section {@attach att('b22')} bind:this={refs.e21} onping={() => console.log('heard h23')}></section>
		<C0 />
	</div>
{/if}
