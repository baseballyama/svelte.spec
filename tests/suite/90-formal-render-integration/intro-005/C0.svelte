<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('f1');
		return () => console.log('~f1');
	});
	const cls = 'c';
	const refs = {};
</script>

<section use:act={'a3'} onping={() => console.log('heard h4')}>
	<article class={cls}></article>
	<svelte:element this={'article'} {@attach att('b7')} class={cls} {@attach att('b8')} onping={() => console.log('heard h9')}></svelte:element>
</section>
