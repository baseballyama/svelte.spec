<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('d');
	const f1 = fn('f');
	const f2 = fn('d');
	const f3 = fn('f');
	const f4 = fn('d');
	const f5 = fn('f');
</script>

<svelte:window
	class:c={values.v}
	onclick={values.h}
	style:color={values.v}
	{@attach values.x}
	class:d={f0()}
	style:--e={values.v}
	style:--f={f1()}
/>
<svelte:document
	class:c={values.v}
	onclick={values.h}
	style:color={values.v}
	{@attach values.x}
	class:d={f2()}
	style:--e={values.v}
	style:--f={f3()}
/>
<svelte:body
	class:c={values.v}
	onclick={values.h}
	style:color={values.v}
	{@attach values.x}
	class:d={f4()}
	style:--e={values.v}
	style:--f={f5()}
/>
