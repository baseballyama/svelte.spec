<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B window click');
	const f1 = fn('B window mouseenter', { stop: true });
	const f2 = fn('B window mouseentercapture');
	const f3 = fn('B document clickcapture');
	const f4 = fn('B document myevent');
	const f5 = fn('B body touchmovecapture');
	const f6 = fn('B body mouseentercapture');
</script>

<svelte:window
	use:values.act={values.x}
	onclick={f0}
	ontouchmove={values.i}
	onmouseenter={f1}
	onmouseentercapture={f2}
/>
<svelte:document
	onclickcapture={f3}
	onmyevent={f4}
	use:values.act={values.p}
	onmyeventcapture={values.i}
/>
<svelte:body
	{@attach values.h}
	onclickcapture={values.h}
	ontouchmove={values.h}
	use:values.act={values.x}
	ontouchmovecapture={f5}
	onmouseentercapture={f6}
	onmyeventcapture={values.i}
/>
