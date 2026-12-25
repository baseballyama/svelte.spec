<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('A window click');
	const f1 = fn('A window touchmovecapture');
	const f2 = fn('A document touchmovecapture');
	const f3 = fn('A body mouseentercapture');
</script>

<svelte:window
	onclick={f0}
	ontouchmovecapture={f1}
	onmouseenter={values.h}
	onmyevent={values.i}
/>
<svelte:document
	ontouchmovecapture={f2}
	use:values.act={values.p}
	{@attach values.h}
	onmyevent={values.h}
/>
<svelte:body
	onclick={values.h}
	{@attach values.x}
	ontouchmove={values.h}
	onmouseenter={values.h}
	onmouseentercapture={f3}
/>
