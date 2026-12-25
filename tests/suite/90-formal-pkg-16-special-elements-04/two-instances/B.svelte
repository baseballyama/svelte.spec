<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B window onmyeventcapture');
	const f1 = fn('B document onmyeventcapture');
	const f2 = fn('B body onmyeventcapture');
</script>

<svelte:window
	onclick={values.h}
	ontouchstart={values.h}
	onmyeventcapture={f0}
/>
<svelte:document
	onclick={values.h}
	ontouchstart={values.h}
	onmyeventcapture={f1}
/>
<svelte:body
	onclick={values.h}
	ontouchstart={values.h}
	onmyeventcapture={f2}
/>
