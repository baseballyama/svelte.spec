<script>
	import { values } from './page.svelte.js';
</script>

<svelte:window
	onclick={values.window}
	onmyeventcapture={values.h}
/>
<svelte:document
	onclick={values.document}
	onmyeventcapture={values.h}
/>
<svelte:body
	onclick={values.body}
	onmyeventcapture={values.h}
/>
