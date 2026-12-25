<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('B onclick');
	const f1 = fn('B onmyeventcapture');
</script>

<svelte:body
	onclick={f0}
	onmyeventcapture={f1}
	{@attach values.x}
	use:values.act
	bind:this={values.c}
/>
