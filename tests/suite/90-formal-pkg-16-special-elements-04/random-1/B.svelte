<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B window mouseentercapture');
	const f1 = fn('B document myevent');
</script>

<svelte:window
	use:values.act={values.p}
	ontouchmovecapture={values.h}
	onmouseentercapture={f0}
	{@attach values.h}
	onmyeventcapture={values.i}
/>
<svelte:document
	onclick={values.i}
	onmouseentercapture={values.h}
	use:values.act={values.x}
	onmyevent={f1}
/>
<svelte:body
	{@attach values.x}
	onmouseenter={values.h}
/>
