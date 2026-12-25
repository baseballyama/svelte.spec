<script>
	import { fn, values } from './page.svelte.js';

	const f0 = fn('inline', { cleanup: 'inline cleanup' });
</script>

<svelte:document
	use:values.act
	{@attach values.x}
	use:values.with={values.p}
	{@attach f0}
	use:values.plain={values.p}
/>
