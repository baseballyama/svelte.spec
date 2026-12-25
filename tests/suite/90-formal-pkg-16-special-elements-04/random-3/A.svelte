<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('A window click', { stop: true });
	const f1 = fn('A window myeventcapture');
	const f2 = fn('A body clickcapture');
</script>

<svelte:window
	{@attach values.x}
	onclick={f0}
	onclickcapture={values.i}
	onmouseenter={values.h}
	onmouseentercapture={values.h}
	use:values.act={values.x}
	onmyeventcapture={f1}
/>
<svelte:document
	{@attach values.h}
	ontouchmove={values.h}
	use:values.act={values.p}
	onmyevent={values.i}
/>
<svelte:body
	use:values.act={values.p}
	onclick={values.i}
	onclickcapture={f2}
	ontouchmove={values.h}
	onmouseenter={values.h}
	{@attach values.x}
	onmouseentercapture={values.h}
/>
