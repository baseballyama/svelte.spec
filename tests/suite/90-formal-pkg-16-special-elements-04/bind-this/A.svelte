<script>
	import { values } from './page.svelte.js';
</script>

<svelte:document
	bind:this={values.doc}
	use:values.act={values.doc}
/>
<svelte:body
	use:values.act={values.body}
	bind:this={values.body}
/>
<svelte:window
	bind:this={values.win}
/>
