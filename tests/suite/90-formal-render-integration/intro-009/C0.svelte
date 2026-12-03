<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('f3');
		return () => console.log('~f3');
	});
	$effect(() => {
		console.log('f4');
		return () => console.log('~f4');
	});
	const cls = 'c';
	const refs = {};
</script>

<section class={cls} bind:this={refs.e5}></section>
<span class={cls} onping={() => console.log('heard h7')}></span>
