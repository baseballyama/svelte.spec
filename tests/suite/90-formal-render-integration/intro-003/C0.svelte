<script>
	import { act, att } from './directives.js';
	$effect.pre(() => console.log('p2'));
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

<span bind:this={refs.e5}>
	<article {@attach att('b7')} class={cls} bind:this={refs.e6}></article>
	<div {@attach att('b9')} class={cls}></div>
</span>
<div class={cls}></div>
