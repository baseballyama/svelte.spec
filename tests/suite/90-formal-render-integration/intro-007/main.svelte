<script>
	import { act, att, tr } from './directives.js';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<span onping={() => console.log('heard h1')} use:act={'a2'}>
		<div use:act={'a4'} onping={() => console.log('heard h5')}></div>
	</span>
{/if}
