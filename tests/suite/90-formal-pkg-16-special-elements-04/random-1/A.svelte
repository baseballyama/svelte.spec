<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('A body myeventcapture');
</script>

<svelte:body
	{@attach values.x}
	ontouchmovecapture={values.i}
	onmouseentercapture={values.h}
	use:values.act={values.p}
	onmyeventcapture={f0}
/>
