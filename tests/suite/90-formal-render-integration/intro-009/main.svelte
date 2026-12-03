<script>
	import { act, att, tr } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<span in:tr={{ label: 't1', ref: null }} class={cls}>
		<div>
			<C0 />
		</div>
	</span>
{/if}
