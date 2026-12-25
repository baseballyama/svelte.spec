<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B window myevent');
	const f1 = fn('B window myeventcapture');
	const f2 = fn('B document clickcapture');
	const f3 = fn('B document touchmove');
	const f4 = fn('B body click');
	const f5 = fn('B body clickcapture');
	const f6 = fn('B body touchmovecapture');
</script>

<svelte:window
	onclick={values.i}
	onclickcapture={values.h}
	onmouseenter={values.h}
	{@attach values.h}
	onmyevent={f0}
	use:values.act={values.p}
	onmyeventcapture={f1}
/>
<svelte:document
	onclickcapture={f2}
	ontouchmove={f3}
	{@attach values.h}
	onmyeventcapture={values.i}
/>
<svelte:body
	onclick={f4}
	onclickcapture={f5}
	{@attach values.h}
	ontouchmovecapture={f6}
	onmouseenter={values.h}
	onmouseentercapture={values.i}
/>
