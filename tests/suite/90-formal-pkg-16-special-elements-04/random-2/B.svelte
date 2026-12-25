<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B window mouseentercapture');
	const f1 = fn('B window myevent');
	const f2 = fn('B document touchmove');
	const f3 = fn('B document mouseenter');
	const f4 = fn('B document mouseentercapture');
	const f5 = fn('B body touchmove');
	const f6 = fn('B body mouseentercapture');
</script>

<svelte:window
	ontouchmove={values.i}
	{@attach values.x}
	onmouseenter={values.i}
	onmouseentercapture={f0}
	onmyevent={f1}
/>
<svelte:document
	onclick={values.h}
	{@attach values.h}
	ontouchmove={f2}
	onmouseenter={f3}
	onmouseentercapture={f4}
	onmyevent={values.h}
/>
<svelte:body
	ontouchmove={f5}
	use:values.act={values.x}
	onmouseentercapture={f6}
	onmyevent={values.h}
/>
