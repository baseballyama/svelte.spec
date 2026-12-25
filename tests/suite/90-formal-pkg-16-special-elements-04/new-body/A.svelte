<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('A onclick');
	const f1 = fn('A onmyeventcapture');
</script>

<svelte:body
	onclick={f0}
	onmyeventcapture={f1}
	{@attach values.x}
	use:values.act
	bind:this={values.a}
/>
