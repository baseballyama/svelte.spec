<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('window onclick');
	const f1 = fn('window onmyeventcapture');
	const f2 = fn('document onclickcapture');
	const f3 = fn('document onclick');
</script>

<svelte:window
	onclickcapture={values.h}
	onclick={f0}
	onmyeventcapture={f1}
/>
<svelte:document
	onclickcapture={f2}
	onclick={f3}
/>
