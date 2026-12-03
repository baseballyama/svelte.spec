<script>
	import { act, att } from './directives.js';
	$effect.pre(() => console.log('p1'));
	$effect(() => {
		console.log('f2');
		return () => console.log('~f2');
	});
	const cls = 'c';
	const refs = {};
</script>

<article class={cls}></article>
<span {@attach att('b5')}>
	<span {@attach att('b7')} onping={() => console.log('heard h8')}></span>
	<span class={cls}></span>
</span>
