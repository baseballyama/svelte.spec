<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('A window touchmove');
	const f1 = fn('A body click');
	const f2 = fn('A body touchmovecapture');
	const f3 = fn('A body mouseenter');
	const f4 = fn('A body mouseentercapture');
</script>

<svelte:window
	use:values.act={values.x}
	onclickcapture={values.i}
	ontouchmove={f0}
	{@attach values.h}
	onmouseenter={values.i}
/>
<svelte:body
	onclick={f1}
	ontouchmove={values.i}
	ontouchmovecapture={f2}
	use:values.act={values.x}
	onmouseenter={f3}
	onmouseentercapture={f4}
/>
